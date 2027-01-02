import OMAStatements.S_oeis_a085495_c2
import Mathlib

/-! Part (i) is the proof on upstream main of oeis-a085495 by @TopoCatBundle (PR 428033), copied with
the statement namespace renamed. Part (ii), in namespace A085495Int at the end, uses its lemmas
SongBlocks.coordinates and FreeJordan.integral_action. -/

-- Credit: @TopoCatBundle

/-!
# Song's conjecture on maximal finite subgroups over the rationals

For every positive integer n, twice the largest order in SL(n,Q) equals
the largest order in GL(n,Q). See Jianing Song's comment on OEIS A085495
at https://oeis.org/A085495 and the formal statement by @Dugongue.

## Guide to the proof

The two directions are order comparisons. The determinant has image of
order at most two on any finite rational linear group. For the opposite
direction, DirectOrder.doubling constructs a finite comparison group of
at least twice the order of each determinant-one group. Odd dimensions
and proper finite overgroups are immediate. A reducible maximal group
splits into two smaller factors to which induction applies.

In every positive even dimension the signed permutation group suffices
in the irreducible maximal case. DirectOrder.signed_bound gives the
uniform bound 2 |G| <= 2^n n! for such groups of determinant one. It
uses no assumption on the simple composition factors.
The Minkowski bound also proves that both suprema in the formal
statement are attained by finite subgroups.

Start with the rational Minkowski divisor. At the primes 2, 3, 7, 11 and
19 we save the factor DirectOrder.gain. For the odd primes we compare a
Sylow subgroup with independent cyclotomic rotations. A single rotation
on one coordinate is forbidden. The shortest vectors of an invariant
lattice detect this obstruction. Averaging powers of a rotation bounds
the cost of moving a shortest vector. Cyclic windows then give sufficiently
many coordinates to determine each allowed rotation (MaskEstimate).

To compare with 2^n n!, remove n! prime by prime. The remaining exponents
satisfy DirectOrder.excess_step. At each level the intervals of integers
assigned to different primes are disjoint. This gives a uniform product
bound for primes above 126 (DirectOrder.bucket_bound). For the smaller
primes, use interval comparisons up to rank 8192 and an exponential
estimate thereafter. Ranks 4, 12, 48, 60, 72, 84 and 180 require extra
square class obstructions, handled in DirectOrder.short_range.

## Provenance

Adapted from the reductions and proofs in lefttosolve2/open-math-agents,
under the Apache License 2.0. The odd-dimensional construction and
determinant kernel use @notswizz's reduction oeis-a085495.R1, with the
odd/even split suggested by @MartinFoxy. The comparison and block
arguments are from PR 403065, with source credits retained below.
Some auxiliary lemmas are from my proofs in PRs 405581 and 421841.
The uniform comparison bypasses the Jordan index hypothesis of PR
403065 and the separate factor-four comparison in low ranks.
-/

section
open Matrix OMA.S_oeis_a085495_c2

namespace SongDeterminant

variable {n : ℕ}

theorem sc_comm (g : GL (Fin n) ℚ) (u : ℤˣ) :
    Commute g (Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom u) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

theorem det_sc_neg (hn : Odd n) : GeneralLinearGroup.det
    (Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom (-1)) = -1 := by
  ext
  simp [Matrix.det_neg, hn.neg_one_pow]

theorem double (hn : Odd n) (H : Subgroup (SpecialLinearGroup (Fin n) ℚ)) [Finite H] :
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ Nat.card K = 2 * Nat.card H := by
  set f : H × ℤˣ →* GL (Fin n) ℚ :=
    (SpecialLinearGroup.toGL.comp H.subtype).noncommCoprod
      (Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom)
      (fun _ _ => sc_comm _ _) with hf
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨h, u⟩ hh
    simp only [hf, MonoidHom.noncommCoprod_apply, MonoidHom.comp_apply] at hh
    have hd := congrArg GeneralLinearGroup.det hh
    rw [map_mul, map_one] at hd
    have h1 : GeneralLinearGroup.det (SpecialLinearGroup.toGL (H.subtype h)) = 1 := by
      ext; simp
    rw [h1, one_mul] at hd
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [map_one, mul_one] at hh
      have : H.subtype h = 1 := SpecialLinearGroup.toGL_injective (by simpa using hh)
      ext1
      · exact Subtype.ext (by simpa using this)
      · rfl
    · rw [det_sc_neg hn] at hd
      exact absurd hd (by decide)
  refine ⟨f.range, ?_, ?_⟩
  · exact Set.finite_range _ |>.to_subtype
  · have : Nat.card f.range = Nat.card (H × ℤˣ) := Nat.card_range_of_injective hinj
    rw [this, Nat.card_prod, mul_comm]
    congr
    simp [Nat.card_eq_fintype_card]

theorem units_rat_torsion (x : ℚˣ) (m : ℕ) (hm : m ≠ 0) (hx : x ^ m = 1) : x = 1 ∨ x = -1 := by
  have h1 : ((x : ℚ)) ^ m = 1 := by
    have := congrArg Units.val hx; simpa using this
  have h2 : |(x : ℚ)| ^ m = 1 := by rw [← abs_pow, h1, abs_one]
  have h3 : |(x : ℚ)| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) hm).mp h2
  rcases abs_eq (zero_le_one) |>.mp h3 with h | h
  · left; ext; simpa using h
  · right; ext; simpa using h

theorem halve (H : Subgroup (GL (Fin n) ℚ)) [Finite H] :
    ∃ K : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite K ∧ Nat.card H ≤ 2 * Nat.card K := by
  set d : H →* ℚˣ := GeneralLinearGroup.det.comp H.subtype with hd
  have hr : Nat.card d.range ≤ 2 := by
    have hsub : (d.range : Set ℚˣ) ⊆ {1, -1} := by
      rintro _ ⟨h, rfl⟩
      have hm : Nat.card H ≠ 0 := Nat.card_pos.ne'
      have : (d h) ^ Nat.card H = 1 := by
        rw [← map_pow, pow_card_eq_one', map_one]
      rcases units_rat_torsion _ _ hm this with h1 | h1 <;> simp [h1]
    calc Nat.card d.range = (d.range : Set ℚˣ).ncard := (Nat.card_coe_set_eq _)
      _ ≤ ({1, -1} : Set ℚˣ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
        rw [Set.ncard_pair (by decide)]
  have e : d.ker ≃ H.comap SpecialLinearGroup.toGL :=
    { toFun := fun h => ⟨⟨h.1.1.1, by
          have := h.2
          rw [MonoidHom.mem_ker] at this
          have := congrArg Units.val this
          simpa [hd] using this⟩, by
          show SpecialLinearGroup.toGL _ ∈ H
          convert h.1.2 using 1
          exact Units.ext rfl⟩
      invFun := fun s => ⟨⟨SpecialLinearGroup.toGL s.1, s.2⟩, by
          rw [MonoidHom.mem_ker]; ext; simp [hd]⟩
      left_inv := fun h => Subtype.ext (Subtype.ext (Units.ext rfl))
      right_inv := fun s => Subtype.ext (Subtype.ext rfl) }
  refine ⟨H.comap SpecialLinearGroup.toGL, ?_, ?_⟩
  · exact Finite.of_equiv _ e
  · rw [← Nat.card_congr e, Subgroup.card_eq_card_quotient_mul_card_subgroup d.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange d).toEquiv]
    exact Nat.mul_le_mul_right _ hr

end SongDeterminant
end

-- Credit: @TopoCatBundle
-- Source: https://oeis.org/A085495 (Jianing Song's conjecture).
-- Credit: @kumagi for the invariant complement, block transport, wreath product
-- and induction in small dimensions. Here we extend the induction to all ranks.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401467 (ee4cf61035251548e1f03034622df5d14a02a6c3)
-- Credit: @Hilbert-1205 for the signed permutation subgroup.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b4bfc064012b0097e22e7390525fa41a6e6d46d/reductions/oeis-a085495.R3.lean#L10-L58

namespace SongBlocks
open Matrix OMA.S_oeis_a085495_c2
open SongDeterminant

lemma signed (n : ℕ) : ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧
    Nat.card K = 2 ^ n * n.factorial := by
  let M (b : Fin n → Bool) (p : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j => if p i = j then (if b i then -1 else 1) else 0
  have mul (b c : Fin n → Bool) (p q : Equiv.Perm (Fin n)) :
      M b p * M c q = M (fun i => xor (b i) (c (p i))) (p.trans q) := by
    ext i j
    simp only [Matrix.mul_apply, M, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Equiv.trans_apply]
    by_cases hb : b i = true <;> by_cases hc : c (p i) = true <;>
      by_cases e : q (p i) = j <;> simp [hb,hc,e]
  have one : M (fun _ => false) (Equiv.refl _) = 1 := by
    ext i j
    simp [M, Matrix.one_apply]
  let U (b : Fin n → Bool) (p : Equiv.Perm (Fin n)) : GL (Fin n) ℚ :=
    ⟨M b p, M (b ∘ p.symm) p.symm, by
      rw [mul]
      simpa [Function.comp_def] using one, by
      rw [mul]
      simpa [Function.comp_def] using one⟩
  let f : (Fin n → Bool) × Equiv.Perm (Fin n) → GL (Fin n) ℚ := fun x => U x.1 x.2
  let K : Subgroup (GL (Fin n) ℚ) := {
    carrier := Set.range f
    one_mem' := ⟨⟨fun _ => false, Equiv.refl _⟩, Units.ext one⟩
    mul_mem' := by
      rintro _ _ ⟨⟨b,p⟩, rfl⟩ ⟨⟨c,q⟩,rfl⟩
      exact ⟨⟨_,_⟩, Units.ext (mul b c p q).symm⟩
    inv_mem' := by
      rintro _ ⟨⟨b,p⟩, rfl⟩
      exact ⟨⟨b ∘ p.symm,p.symm⟩, Units.ext rfl⟩ }
  have inj : Function.Injective f := by
    rintro ⟨b,p⟩ ⟨c,q⟩ eq
    have e (i : Fin n) : M b p i (p i) = M c q i (p i) :=
      congrArg (fun u : GL (Fin n) ℚ => u.val i (p i)) eq
    have pq : q = p := by
      apply Equiv.ext
      intro i
      by_contra h
      have hi := e i
      cases hb : b i <;> simp [M,h,hb] at hi
    subst q
    have bc : b = c := by
      funext i
      have hi := e i
      cases hb : b i <;> cases hc : c i <;> first | rfl | norm_num [M,hb,hc] at hi
    rw [bc]
  refine ⟨K, show Finite (Set.range f) from Set.finite_range f, ?_⟩
  change Nat.card (Set.range f) = _
  rw [Nat.card_range_of_injective inj, Nat.card_prod, Nat.card_fun, Nat.card_perm]
  simp

-- Credit: @nixhound for the plane argument and @notswizz for the order comparison.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a085495.R2.lean#L24-L235 (via LTS Wiki)
variable {n : ℕ}
-- Credit: @thatoneguy006 for the proper subgroup comparison in LowRank.proper_double.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1882e16f728928488d86eba273eea07fcd1267ea/reductions/oeis-a085495.R1.H1.R2.lean#L9-L20
variable {V W U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup U] [Module ℚ U]

theorem invariant_complement (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (P : Submodule ℚ V)
    (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P) :
    ∃ Q : Submodule ℚ V, IsCompl P Q ∧ ∀ g ∈ G, ∀ x ∈ Q, g x ∈ Q := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨W,hW⟩ := P.exists_isCompl
  let p := P.projection W hW
  let f (g : G) : V →ₗ[ℚ] V := g.val.symm.toLinearMap.comp (p.comp g.val.toLinearMap)
  have hf (g : G) (x : V) : f g x = g.val.symm (p (g.val x)) := rfl
  have land (g : G) (x : V) : f g x ∈ P := by
    exact hP (g.val⁻¹) (G.inv_mem g.property) _ ((P.projectionOnto W hW) (g.val x)).property
  let A : V →ₗ[ℚ] V := (Fintype.card G : ℚ)⁻¹ • (∑ g : G, f g)
  have ha (x : V) : A x = (Fintype.card G : ℚ)⁻¹ • ∑ g : G, f g x := by
    simp [A,LinearMap.sum_apply]
  have ran (x) : A x ∈ P := by rw [ha];exact P.smul_mem _ (P.sum_mem fun i _ => land i x)
  let B : V →ₗ[ℚ] P := A.codRestrict P ran
  have fixed (x : P) : B x = x := by
    have h (g : G) : f g x = x := by
      rw [hf]
      have hx := hP g.val g.property x x.property
      have he : p (g.val x) = g.val x := Submodule.projection_apply_left hW ⟨_,hx⟩
      rw [he,LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change A x = x.val
    rw [ha]
    simp only [h,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ]
    exact inv_smul_smul₀ (by positivity) _
  refine ⟨B.ker,LinearMap.isCompl_of_proj fixed,?_⟩
  intro g hg x hx
  let t : G := ⟨g,hg⟩
  have sum : (∑ u : G, f u (g x)) = ∑ v : G, g (f v x) := by
    apply Fintype.sum_equiv (Equiv.mulRight t)
    intro u
    change f u (g x) = g (f (u*t) x)
    rw [hf,hf]
    change _ = g (g.symm (u.val.symm (p (u.val (g x)))))
    rw [LinearEquiv.apply_symm_apply]
  have eq : A (g x) = g (A x) := by rw [ha,ha,sum,map_smul,map_sum]
  have hz : A x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx : B x = 0)
  exact LinearMap.mem_ker.mpr (Subtype.ext (show A (g x) = 0 by rw [eq,hz,map_zero]))

theorem restrict_group (G : Subgroup (V ≃ₗ[ℚ] V)) (P : Submodule ℚ V)
    (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P) :
    ∃ f : G →* (P ≃ₗ[ℚ] P), ∀ g : G, ∀ x : P, (f g x : V) = g.val x := by
  have hs (g : G) : P.map g.val.toLinearMap = P := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hP _ g.property _ hx
    · intro hy
      exact ⟨g.val.symm y,hP _ (G.inv_mem g.property) _ hy,g.val.apply_symm_apply y⟩
  refine ⟨{ toFun := fun g => g.val.ofSubmodules P P (hs g)
            map_one' := ?_
            map_mul' := ?_ },fun _ _ => rfl⟩
  · ext x; rfl
  · intro g h;ext x;rfl

theorem blocks (e : (U × W) ≃ₗ[ℚ] V)
    (A : Subgroup (U ≃ₗ[ℚ] U)) (B : Subgroup (W ≃ₗ[ℚ] W)) [Finite A] [Finite B] :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ Nat.card K = Nat.card A * Nat.card B ∧
      ∀ a ∈ A, ∀ b ∈ B, e.symm.trans ((a.prodCongr b).trans e) ∈ K := by
  let f : A × B →* (V ≃ₗ[ℚ] V) :=
    { toFun := fun p => e.symm.trans ((p.1.val.prodCongr p.2.val).trans e)
      map_one' := by
        ext x
        exact e.apply_symm_apply x
      map_mul' := by
        rintro ⟨a,b⟩ ⟨c,d⟩
        ext x
        simp only [LinearEquiv.mul_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
        rfl }
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have he' (x : U) (y : W) : (a.val x,b.val y) = (c.val x,d.val y) := by
      apply e.injective
      have h := DFunLike.congr_fun he (e (x,y))
      simpa only [f,MonoidHom.coe_mk,OneHom.coe_mk,LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply] using h
    exact Prod.ext (Subtype.ext (LinearEquiv.ext fun x => congrArg Prod.fst (he' x 0)))
      (Subtype.ext (LinearEquiv.ext fun y => congrArg Prod.snd (he' 0 y)))
  refine ⟨f.range,(Set.finite_range f).to_subtype,?_,fun a ha b hb => ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩⟩
  exact (Nat.card_range_of_injective inj).trans (Nat.card_prod A B)

theorem block_det [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (e : (U × W) ≃ₗ[ℚ] V) (a : U ≃ₗ[ℚ] U) :
    LinearEquiv.det (e.symm.trans ((a.prodCongr (1 : W ≃ₗ[ℚ] W)).trans e)) =
      LinearEquiv.det a := by
  refine (LinearEquiv.det_conj (a.prodCongr (1 : W ≃ₗ[ℚ] W)) e).trans ?_
  rw [← Units.val_inj,LinearEquiv.coe_det,LinearEquiv.coe_det]
  change LinearMap.det (a.toLinearMap.prodMap (1 : Module.End ℚ W)) = _
  rw [LinearMap.det_prodMap,map_one,mul_one]

theorem block_det_right [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (e : (U × W) ≃ₗ[ℚ] V) (a : W ≃ₗ[ℚ] W) :
    LinearEquiv.det (e.symm.trans (((1 : U ≃ₗ[ℚ] U).prodCongr a).trans e)) =
      LinearEquiv.det a := by
  refine (LinearEquiv.det_conj ((1 : U ≃ₗ[ℚ] U).prodCongr a) e).trans ?_
  rw [← Units.val_inj,LinearEquiv.coe_det,LinearEquiv.coe_det]
  change LinearMap.det ((1 : Module.End ℚ U).prodMap a.toLinearMap) = _
  rw [LinearMap.det_prodMap,map_one,one_mul]

theorem split_case [FiniteDimensional ℚ V] (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (P : Submodule ℚ V) (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P)
    (replaceG : ∀ A : Subgroup (P ≃ₗ[ℚ] P), Finite A → (∀ a ∈ A, LinearEquiv.det a = 1) →
      ∃ C : Subgroup (P ≃ₗ[ℚ] P), Finite C ∧ 2*Nat.card A ≤ Nat.card C)
    (replaceQ : ∀ Q : Submodule ℚ V, IsCompl P Q →
      ∀ A : Subgroup (Q ≃ₗ[ℚ] Q), Finite A → (∀ a ∈ A, LinearEquiv.det a = 1) →
      ∃ C : Subgroup (Q ≃ₗ[ℚ] Q), Finite C ∧ 2*Nat.card A ≤ Nat.card C) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4*Nat.card G ≤ Nat.card K := by
  obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
  obtain ⟨f,hf⟩ := restrict_group G P hP
  obtain ⟨g,hg⟩ := restrict_group G Q hQ
  let e := P.prodEquivOfIsCompl Q hq
  have fa : Finite f.range := (Set.finite_range f).to_subtype
  have fb : Finite g.range := (Set.finite_range g).to_subtype
  obtain ⟨K,fK,card,mem⟩ := blocks e f.range g.range
  have sub : G ≤ K := by
    intro x hx
    let t : G := ⟨x,hx⟩
    have eq : e.symm.trans (((f t).prodCongr (g t)).trans e) = x := by
      ext y
      obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective y
      simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply]
      change (f t u : V) + (g t v : V) = x (u.val+v.val)
      rw [hf,hg,map_add]
    exact eq ▸ mem _ ⟨t,rfl⟩ _ ⟨t,rfl⟩
  have eq := hmax K fK sub
  have detA (a) (ha : a ∈ f.range) : LinearEquiv.det a = 1 := by
    rw [← block_det e a]
    apply det
    rw [eq]
    exact mem _ ha _ g.range.one_mem
  obtain ⟨C,hC,le⟩ := replaceG f.range fa detA
  have detB (b) (hb : b ∈ g.range) : LinearEquiv.det b = 1 := by
    rw [← block_det_right e b]
    apply det
    rw [eq]
    exact mem _ f.range.one_mem _ hb
  obtain ⟨B,hB,leB⟩ := replaceQ Q hq g.range fb detB
  obtain ⟨D,hD,eqD,_⟩ := blocks e C B
  refine ⟨D,hD,?_⟩
  rw [eq,card,eqD]
  exact (by linarith [Nat.mul_le_mul le leB])

theorem wreath {t : ℕ} [Nontrivial U] (e : V ≃ₗ[ℚ] (Fin t → U))
    (A : Subgroup (U ≃ₗ[ℚ] U)) [Finite A] :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ Nat.card K = t.factorial * Nat.card A ^ t ∧
      ∀ g : V ≃ₗ[ℚ] V, (∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a ∈ A,
        ∀ x : V, e (g x) i = a (e x (σ i))) → g ∈ K := by
  classical
  let F (p : Equiv.Perm (Fin t) × (Fin t → A)) : V ≃ₗ[ℚ] V :=
    ((e.trans (LinearEquiv.piCongrLeft' ℚ (fun _ => U) p.1.symm)).trans
      (LinearEquiv.piCongrRight (fun i => (p.2 i).val))).trans e.symm
  have act (p) (x) (i) : e (F p x) i = (p.2 i).val (e x (p.1 i)) := by
    simp [F,LinearEquiv.piCongrLeft'_apply]
  have uniq {g h : V ≃ₗ[ℚ] V} (hh : ∀ x i, e (g x) i = e (h x) i) : g = h :=
    LinearEquiv.ext fun x => e.injective (funext (hh x))
  have inj : Function.Injective F := by
    intro p q eq
    have he (y : Fin t → U) (i) : (p.2 i).val (y (p.1 i)) = (q.2 i).val (y (q.1 i)) := by
      have h := congrArg (fun g : V ≃ₗ[ℚ] V => e (g (e.symm y)) i) eq
      simpa only [act,e.apply_symm_apply] using h
    apply Prod.ext
    · apply Equiv.Perm.ext
      intro i
      by_contra ne
      obtain ⟨u,hu⟩ := exists_ne (0:U)
      have h := he (Pi.single (p.1 i) u) i
      rw [Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm ne),map_zero] at h
      exact hu ((p.2 i).val.injective (by rw [h,map_zero]))
    · funext i
      exact Subtype.ext (LinearEquiv.ext fun u => he (fun _ => u) i)
  let K : Subgroup (V ≃ₗ[ℚ] V) :=
    { carrier := Set.range F
      one_mem' := by
        refine ⟨(1,fun _ => 1),uniq ?_⟩
        intro x i
        rw [act];rfl
      mul_mem' := by
        rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
        refine ⟨(q.1*p.1,fun i => p.2 i * q.2 (p.1 i)),uniq ?_⟩
        intro x i
        rw [act,LinearEquiv.mul_apply,act,act];rfl
      inv_mem' := by
        rintro _ ⟨p,rfl⟩
        refine ⟨(p.1.symm,fun i => (p.2 (p.1.symm i))⁻¹),?_⟩
        apply eq_inv_of_mul_eq_one_left
        apply uniq
        intro x i
        rw [LinearEquiv.mul_apply,act]
        change (p.2 (p.1.symm i)).val.symm (e (F p x) (p.1.symm i)) = e x i
        rw [act,LinearEquiv.symm_apply_apply,Equiv.apply_symm_apply] }
  refine ⟨K,(Set.finite_range F).to_subtype,?_,?_⟩
  · change Nat.card (Set.range F) = _
    rw [Nat.card_range_of_injective inj,Nat.card_prod,Nat.card_fun,Nat.card_perm,Nat.card_fin]
  · rintro g ⟨σ,hσ⟩
    choose a ha he using hσ
    refine ⟨(σ,fun i => ⟨a i,ha i⟩),uniq ?_⟩
    intro x i
    rw [act,he]

theorem transitive_blocks [Nontrivial U] {t : ℕ}
    (G : Subgroup (V ≃ₗ[ℚ] V))
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t)
    (move : ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a : U ≃ₗ[ℚ] U,
      ∀ x : V, e (g x) i = a (e x (σ i))) :
    ∀ i, ∃ g ∈ G, ∃ a : U ≃ₗ[ℚ] U, ∀ x : V, e (g x) j = a (e x i) := by
  let P : Submodule ℚ V :=
    { carrier := {x | ∀ g ∈ G, e (g x) j = 0}
      zero_mem' := fun g _ => by simp
      add_mem' := by
        intro x y hx hy g hg
        rw [map_add,map_add,Pi.add_apply,hx g hg,hy g hg,add_zero]
      smul_mem' := by
        intro c x hx g hg
        rw [map_smul,map_smul,Pi.smul_apply,hx g hg,smul_zero] }
  obtain ⟨u,hu⟩ := exists_ne (0:U)
  have bot : P = ⊥ := by
    rcases ir P (fun g hg x hx k hk => hx (k*g) (G.mul_mem hk hg)) with h|h
    · exact h
    have hmem : e.symm (fun _ => u) ∈ P := h.symm ▸ Submodule.mem_top
    have he : e (e.symm (fun _ => u)) j = 0 := hmem 1 G.one_mem
    rw [e.apply_symm_apply] at he
    exact (hu he).elim
  intro i
  let x := e.symm (Pi.single i u)
  have hx : e x = Pi.single i u := e.apply_symm_apply _
  have hne : x ∉ P := by
    rw [bot,Submodule.mem_bot]
    intro hz
    exact hu (by simpa [hz] using (congrFun hx i).symm)
  by_contra h
  apply hne
  intro g hg
  obtain ⟨σ,hσ⟩ := move g hg
  obtain ⟨a,ha⟩ := hσ j
  have neq : σ j ≠ i := fun he => h ⟨g,hg,a,by rw [← he];exact ha⟩
  rw [ha,hx,Pi.single_eq_of_ne neq,map_zero]

theorem coordinates [FiniteDimensional ℚ V] (hn : Module.finrank ℚ V = n) :
    ∃ E : GL (Fin n) ℚ ≃* (V ≃ₗ[ℚ] V), ∀ g, LinearEquiv.det (E g) = GeneralLinearGroup.det g := by
  let e := LinearEquiv.ofFinrankEq (R:=ℚ) (Fin n → ℚ) V (by simp [hn])
  let E₀ := (GeneralLinearGroup.toLin (R:=ℚ) (n:=Fin n)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ _)
  let E : ( (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) ) ≃* (V ≃ₗ[ℚ] V) :=
    { toFun := fun a => (e.symm.trans a).trans e
      invFun := fun a => (e.trans a).trans e.symm
      left_inv := by intro a;ext x;simp
      right_inv := by intro a;ext x;simp
      map_mul' := by intro a b;ext x;simp [LinearEquiv.mul_apply] }
  refine ⟨E₀.trans E,fun g => ?_⟩
  refine (LinearEquiv.det_conj (E₀ g) e).trans ?_
  rw [← Units.val_inj,LinearEquiv.coe_det]
  exact LinearMap.det_toLin' g.val

theorem from_matrix [FiniteDimensional ℚ V] (hn : Module.finrank ℚ V = n)
    (cover : ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
      ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2*Nat.card H ≤ Nat.card K)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2 * Nat.card G ≤ Nat.card K := by
  obtain ⟨E,hE⟩ := coordinates hn
  let F := E.toMonoidHom.comp SpecialLinearGroup.toGL
  let H := G.comap F
  let f : H → G := fun h => ⟨F h.val,h.property⟩
  have inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (SpecialLinearGroup.toGL_injective (E.injective (congrArg Subtype.val he)))
  have sur : Function.Surjective f := by
    intro g
    let m := E.symm g.val
    have hm : E m = g.val := E.apply_symm_apply _
    have hdet : GeneralLinearGroup.det m = 1 := by rw [← hE,hm];exact det _ g.property
    let a : SpecialLinearGroup (Fin n) ℚ := ⟨m.val,congrArg Units.val hdet⟩
    have he : F a = g.val := by
      change E (SpecialLinearGroup.toGL a) = _
      rw [show SpecialLinearGroup.toGL a = m by exact Units.ext rfl,hm]
    exact ⟨⟨a,show F a ∈ G by rw [he];exact g.property⟩,Subtype.ext he⟩
  have hf : Finite H := Finite.of_injective f inj
  obtain ⟨K,hK,hle⟩ := cover H hf
  let iso := K.equivMapOfInjective E.toMonoidHom E.injective
  refine ⟨_,Finite.of_equiv _ iso.toEquiv,?_⟩
  rw [← Nat.card_congr iso.toEquiv,← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)]
  exact hle

end SongBlocks

/- H2Proof -/
section
private theorem from_blocks {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (G : Subgroup (V ≃ₗ[ℚ] V)) (ι : Type) [Finite ι] [Nontrivial ι]
    (P : ι → Submodule ℚ V) (hn : ∀ i, P i ≠ ⊥) (hi : iSupIndep P)
    (hs : (⨆ i, P i) = ⊤)
    (ht : ∀ i j, ∃ g : G, (P i).map g.val.toLinearMap = P j)
    (hg : ∀ (g : G) (i : ι), ∃ j, (P i).map g.val.toLinearMap = P j) :
    ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
      ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
        ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i)) := by
  classical
  let := Fintype.ofFinite ι
  let i₀ : ι := Classical.arbitrary ι
  let u := Module.finrank ℚ (P i₀)
  let : Nontrivial (P i₀) := Submodule.nontrivial_iff_ne_bot.mpr (hn i₀)
  have hu : 0 < u := Module.finrank_pos
  choose r hr using fun i => ht i i₀
  let b : ∀ i, (P i) ≃ₗ[ℚ] (Fin u → ℚ) := fun i =>
    ((r i).val.ofSubmodules (P i) (P i₀) (hr i)).trans (Module.finBasis ℚ (P i₀)).equivFun
  have hd := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hs
  let d : V ≃ₗ[ℚ] (∀ i, P i) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hd).symm.trans
      (DirectSum.linearEquivFunOnFintype ℚ ι (fun i => ↥(P i)))
  have own {i : ι} {x : V} (hx : x ∈ P i) : d x i = ⟨x, hx⟩ :=
    hd.ofBijective_coeLinearMap_of_mem hx
  have other {i j : ι} (h : i ≠ j) {x : V} (hx : x ∈ P i) : d x j = 0 :=
    hd.ofBijective_coeLinearMap_of_mem_ne h hx
  let f : V ≃ₗ[ℚ] (ι → Fin u → ℚ) := d.trans (LinearEquiv.piCongrRight b)
  let q := Fintype.equivFin ι
  let e := f.trans (LinearEquiv.funCongrLeft ℚ (Fin u → ℚ) q.symm)
  refine ⟨_, u, Fintype.one_lt_card, hu, e, ?_⟩
  intro g h
  choose p hp using hg ⟨g,h⟩
  have pinj : Function.Injective p := by
    intro i j hij
    apply hi.injective hn
    apply Submodule.map_injective_of_injective (f := g.toLinearMap) g.injective
    exact (hp i).trans ((congrArg P hij).trans (hp j).symm)
  let τ : Equiv.Perm ι := Equiv.ofBijective p (Finite.injective_iff_bijective.mp pinj)
  have hm (i : ι) : (P i).map g.toLinearMap = P (τ i) := hp i
  have maps (i : ι) (x : V) (hx : x ∈ P i) : g x ∈ P (τ i) := by
    rw [← hm i]
    exact ⟨x,hx,rfl⟩
  have coord (i : ι) :
      ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x, f (g x) (τ i) = a (f x i) := by
    let L := g.ofSubmodules (P i) (P (τ i)) (hm i)
    let a := ((b i).symm.trans L).trans (b (τ i))
    refine ⟨a, fun x => ?_⟩
    have hx : x ∈ ⨆ j, P j := by rw [hs]; exact Submodule.mem_top
    refine Submodule.iSup_induction P (motive := fun z => f (g z) (τ i) = a (f z i)) hx ?_ ?_ ?_
    · intro j y hy
      change b (τ i) (d (g y) (τ i)) = a (b i (d y i))
      by_cases hji : j = i
      · subst j
        rw [own (maps i y hy), own hy]
        simp only [a, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        rfl
      · rw [other (τ.injective.ne hji) (maps j y hy), other hji hy]
        simp
    · simp
    · intro y z hy hz
      simp only [map_add, Pi.add_apply, hy, hz]
  refine ⟨q.symm.trans (τ.symm.trans q), fun i => ?_⟩
  obtain ⟨a,ha⟩ := coord (τ.symm (q.symm i))
  refine ⟨a, fun x => ?_⟩
  change f (g x) (q.symm i) = a (f x (q.symm (q (τ.symm (q.symm i)))))
  rw [q.symm_apply_apply]
  simpa only [Equiv.apply_symm_apply] using ha x

noncomputable section
open Module
namespace CyclotomicGap
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable (R : Subalgebra ℚ (Module.End ℚ V))

def piece (v : V) : Submodule ℚ V where
  carrier := {x | ∀ f ∈ R, f v = 0 → f x = 0}
  add_mem' := by
    intro x y hx hy f hf hv
    rw [map_add, hx f hf hv, hy f hf hv, add_zero]
  zero_mem' := by intro f _ _; exact map_zero f
  smul_mem' := by
    intro c x hx f hf hv
    rw [map_smul, hx f hf hv, smul_zero]

theorem mem_piece (x : V) : x ∈ piece R x := by intro f _ hf; exact hf

theorem stable (comm : ∀ f ∈ R, ∀ g ∈ R, f*g=g*f)
    {f : Module.End ℚ V} (hf : f ∈ R) (v x : V) (hx : x ∈ piece R v) :
    f x ∈ piece R v := by
  intro g hg hv
  calc
    _ = (g*f) x := rfl
    _ = (f*g) x := by rw [comm g hg f hf]
    _ = 0 := by rw [Module.End.mul_apply, hx g hg hv, map_zero]

variable (G : Subgroup (V ≃ₗ[ℚ] V))

theorem permutes (conj : ∀ (g : G) f, f ∈ R → g.val.conj f ∈ R)
    (g : G) (v : V) :
    (piece R v).map g.val.toLinearMap = piece R (g.val v) := by
  have aux (k : G) (x y : V) (hx : x ∈ piece R y) :
      k.val x ∈ piece R (k.val y) := by
    intro f hf hy
    have uf : (k⁻¹).val.conj f ∈ R := conj k⁻¹ _ hf
    have a := hx _ uf
    change k.val.symm (f (k.val y)) = 0 → k.val.symm (f (k.val x)) = 0 at a
    simpa using a (by rw [hy, map_zero])
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact aux g y v hy
  · intro h
    refine ⟨g.val.symm x, ?_, g.val.apply_symm_apply x⟩
    have a := aux g⁻¹ x _ h
    change g.val.symm x ∈ piece R (g.val.symm (g.val v)) at a
    rwa [g.val.symm_apply_apply] at a

theorem smallest [FiniteDimensional ℚ V] [Nontrivial V] :
    ∃ v : V, v ≠ 0 ∧ ∀ x ∈ piece R v, x ≠ 0 → piece R x = piece R v := by
  let S : Set ℕ := {d | ∃ v : V, v ≠ 0 ∧ finrank ℚ (piece R v) = d}
  obtain ⟨w,hw⟩ := exists_ne (0 : V)
  have hS : S.Nonempty := ⟨_,w,hw,rfl⟩
  obtain ⟨v,hv,h⟩ := Nat.sInf_mem hS
  refine ⟨v,hv,?_⟩
  intro x hx nx
  apply Submodule.eq_of_le_of_finrank_le
  · intro y hy f hf hf0
    exact hy f hf (hx f hf hf0)
  · rw [h]
    exact Nat.sInf_le (s := S) ⟨x,nx,rfl⟩

theorem separate (comm : ∀ f ∈ R, ∀ g ∈ R, f*g=g*f)
    {ι : Type} [Finite ι] (P : ι → Submodule ℚ V)
    (inj : Function.Injective P)
    (gen : ∀ i, ∃ v, P i = piece R v)
    (minim : ∀ i, ∀ x ∈ P i, x ≠ 0 → piece R x = P i) :
    iSupIndep P := by
  classical
  let := Fintype.ofFinite ι
  have inv (f : Module.End ℚ V) (hf : f ∈ R) (j : ι) : P j ≤ (P j).comap f := by
    obtain ⟨v,hv⟩ := gen j
    rw [hv]
    intro x hx
    exact stable R comm hf v x hx
  rw [iSupIndep_def]
  intro i
  have aux (s : Finset ι) (hi : i ∉ s) : Disjoint (P i) (⨆ j ∈ s, P j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.iSup_insert, Submodule.disjoint_def]
      intro x hx hy
      by_contra nx
      have hn : x ∉ P j := fun h => hi (Finset.mem_insert.mpr
        (.inl (inj ((minim i x hx nx).symm.trans (minim j x h nx)))))
      obtain ⟨v,hv⟩ := gen j
      rw [hv] at hn
      change ¬ ∀ f ∈ R, f v = 0 → f x = 0 at hn
      push Not at hn
      obtain ⟨f,hf,hv0,hx0⟩ := hn
      have keep : (⨆ k ∈ s, P k) ≤ (⨆ k ∈ s, P k).comap f := by
        refine iSup_le fun k => iSup_le fun hk => (inv f hf k).trans ?_
        exact Submodule.comap_mono (le_iSup₂_of_le k hk le_rfl)
      apply hx0
      apply Submodule.disjoint_def.mp (ih (fun h => hi (Finset.mem_insert_of_mem h))) (f x)
        (inv f hf i hx)
      obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp hy
      rw [hv] at hy
      rw [← e, map_add, hy f hf hv0, zero_add]
      exact keep hz
  refine (aux (Finset.univ.erase i) (Finset.notMem_erase _ _)).mono_right ?_
  exact iSup_le fun j => iSup_le fun hj =>
    le_iSup₂_of_le j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) le_rfl

theorem primitive_bound [FiniteDimensional ℚ V] [Finite G] [Nontrivial V]
    (comm : ∀ f ∈ R, ∀ g ∈ R, f*g=g*f)
    (conj : ∀ (g : G) f, f ∈ R → g.val.conj f ∈ R)
    (irr : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
      ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
        ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i))) :
    NoZeroDivisors R ∧ finrank ℚ R ≤ finrank ℚ V := by
  classical
  obtain ⟨v,hv,hmin⟩ := smallest R
  let orbit : G → Submodule ℚ V := fun g => piece R (g.val v)
  let ι := ↥(Set.range orbit)
  let P : ι → Submodule ℚ V := Subtype.val
  have repr (i : ι) : ∃ g : G, P i = piece R (g.val v) := by
    obtain ⟨g,hg⟩ := i.property
    exact ⟨g,hg.symm⟩
  have hn (i : ι) : P i ≠ ⊥ := by
    obtain ⟨g,hg⟩ := repr i
    intro h
    have a := mem_piece R (g.val v)
    rw [← hg,h,Submodule.mem_bot] at a
    exact hv ((map_eq_zero_iff g.val g.val.injective).mp a)
  have gen (i : ι) : ∃ x, P i = piece R x := by
    obtain ⟨g,hg⟩ := repr i
    exact ⟨_,hg⟩
  have minim (i : ι) : ∀ x ∈ P i, x ≠ 0 → piece R x = P i := by
    obtain ⟨g,hg⟩ := repr i
    rw [hg, ← permutes R G conj]
    rintro _ ⟨x,hx,rfl⟩ h
    have nx : x ≠ 0 := fun e => h (by rw [e,map_zero])
    change piece R (g.val x) = _
    rw [← permutes R G conj, hmin x hx nx]
  have hi : iSupIndep P := separate R comm P Subtype.val_injective gen minim
  have ht (i j : ι) : ∃ g : G, (P i).map g.val.toLinearMap = P j := by
    obtain ⟨a,ha⟩ := repr i
    obtain ⟨b,hb⟩ := repr j
    refine ⟨b * a⁻¹, ?_⟩
    rw [ha,hb,permutes R G conj]
    change piece R (b.val (a.val.symm (a.val v))) = _
    rw [a.val.symm_apply_apply]
  have hg (g : G) (i : ι) : ∃ j, (P i).map g.val.toLinearMap = P j := by
    obtain ⟨a,ha⟩ := repr i
    refine ⟨⟨orbit (g*a), g*a, rfl⟩, ?_⟩
    rw [ha,permutes R G conj]
    rfl
  let i₀ : ι := ⟨orbit 1,1,rfl⟩
  have hs : (⨆ i, P i) = ⊤ := by
    have inv (g : G) : (⨆ i, P i).map g.val.toLinearMap ≤ ⨆ i, P i := by
      rw [Submodule.map_iSup]
      refine iSup_le fun i => ?_
      obtain ⟨j,hj⟩ := hg g i
      rw [hj]; exact le_iSup P j
    refine (irr _ (fun g h x hx => inv ⟨g,h⟩ (Submodule.mem_map_of_mem hx))).resolve_left ?_
    intro h
    exact hn i₀ (bot_unique (h ▸ le_iSup P i₀))
  have htop : piece R v = ⊤ := by
    rcases subsingleton_or_nontrivial ι with h|h
    · suffices (⨆ i, P i) ≤ P i₀ by
        rw [hs] at this
        exact top_unique this
      exact iSup_le fun i => le_of_eq (congrArg P (Subsingleton.elim i i₀))
    · exact (prim (from_blocks G ι P hn hi hs ht hg)).elim
  have kill (x : V) (nx : x ≠ 0) (f : R) (hf : f.val x = 0) : f = 0 := by
    have hx : piece R x = ⊤ :=
      (hmin x (by rw [htop]; exact Submodule.mem_top) nx).trans htop
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    have hy : y ∈ piece R x := by rw [hx]; exact Submodule.mem_top
    exact hy _ f.property hf
  let ev : R →ₗ[ℚ] V := (LinearMap.applyₗ v).comp R.val.toLinearMap
  constructor
  · constructor
    intro f g hfg
    by_cases h : g.val v = 0
    · exact Or.inr (kill v hv g h)
    · left
      apply kill _ h f
      change ((f*g : R).val) v = 0
      rw [hfg]
      rfl
  · apply LinearMap.finrank_le_finrank_of_injective (f := ev)
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact kill v hv

end CyclotomicGap
end
open Module
namespace CyclotomicGap

theorem cyc_dvd {A B V : Type} [Group A] [Finite A] [CommRing B] [IsDomain B]
    [Algebra ℚ B] [FiniteDimensional ℚ B] [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [Module B V] [IsScalarTower ℚ B V]
    (f : A →* B) (hf : Function.Injective f) :
    IsCyclic A ∧ (Nat.card A).totient ∣ finrank ℚ V := by
  have : CharZero B := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ B).injective
    simpa using h⟩
  have cyc : IsCyclic A := isCyclic_of_injective_ringHom f hf
  refine ⟨cyc, ?_⟩
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  have hpos : 0 < Nat.card A := Nat.card_pos
  have prim : IsPrimitiveRoot (f x) (Nat.card A) := by
    rw [← hx, ← orderOf_injective f hf]
    exact IsPrimitiveRoot.orderOf _
  have : NeZero ((Nat.card A : ℕ) : B) := ⟨Nat.cast_ne_zero.mpr hpos.ne'⟩
  have he : (Polynomial.aeval (f x)) (Polynomial.cyclotomic (Nat.card A) ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact Polynomial.isRoot_cyclotomic_iff.mpr prim
  have hd := minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hpos) he
    (Polynomial.cyclotomic.monic _ _)
  let : Field B := Field.ofIsUnitOrEqZero fun b => by
    by_cases h : b = 0
    · exact .inr h
    · exact .inl ((Algebra.IsIntegral.isIntegral (R := ℚ) b).isUnit h)
  let K := IntermediateField.adjoin ℚ ({f x} : Set B)
  have hK : finrank ℚ K = (minpoly ℚ (f x)).natDegree :=
    IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) (f x))
  have eq : (Nat.card A).totient = finrank ℚ K := calc
    _ = (Polynomial.cyclotomic (Nat.card A) ℚ).natDegree :=
      (Polynomial.natDegree_cyclotomic (Nat.card A) ℚ).symm
    _ = _ := (congrArg Polynomial.natDegree hd).trans hK.symm
  rw [eq]
  exact dvd_trans (show finrank ℚ K ∣ finrank ℚ B from
    ⟨_, (Module.finrank_mul_finrank ℚ K B).symm⟩)
    ⟨_, (Module.finrank_mul_finrank ℚ B V).symm⟩

open scoped IsMulCommutative in
theorem normal_abelian {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hdim : 0 < finrank ℚ V)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (irr : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
      ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
        ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i)))
    (A : Subgroup G) (normal : A.Normal) (ab : ∀ x y : A, x*y = y*x) :
    IsCyclic A ∧ (Nat.card A).totient ∣ finrank ℚ V := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hdim
  let ev : A → Module.End ℚ V := fun a => a.val.val.toLinearMap
  let R := Algebra.adjoin ℚ (Set.range ev)
  have inR (a : A) : ev a ∈ R := Algebra.subset_adjoin (Set.mem_range_self a)
  have comm0 : ∀ f ∈ Set.range ev, ∀ g ∈ Set.range ev, f * g = g * f := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact congrArg ev (ab a b)
  have : IsMulCommutative R := Algebra.isMulCommutative_adjoin ℚ comm0
  have comm : ∀ f ∈ R, ∀ g ∈ R, f * g = g * f := by
    intro f hf g hg
    exact congrArg (fun x : R => x.val) (mul_comm (⟨f,hf⟩ : R) ⟨g,hg⟩)
  have conj : ∀ (g : G) f, f ∈ R → g.val.conj f ∈ R := by
    intro g
    have inc : R ≤ R.comap (LinearEquiv.conjAlgEquiv ℚ g.val).toAlgHom := by
      apply Algebra.adjoin_le
      rintro _ ⟨a,rfl⟩
      exact inR ⟨g * a.val * g⁻¹, normal.conj_mem _ a.property g⟩
    exact fun f hf => inc hf
  obtain ⟨nz,_⟩ := CyclotomicGap.primitive_bound R G comm conj irr prim
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let f : A →* R :=
    { toFun := fun a => ⟨ev a, inR a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun r : R => r.val x) hab
  exact cyc_dvd (V := V) f inj

end CyclotomicGap
end

/- AbelianOrder -/
section
namespace Short
open Module SongBlocks

open scoped IsMulCommutative in
theorem abelian_irreducible {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hdim : 0 < finrank ℚ V) (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (ab : ∀ x y : G, x*y=y*x)
    (irr : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤) :
    IsCyclic G ∧ (Nat.card G).totient ∣ finrank ℚ V := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hdim
  let ev : G → Module.End ℚ V := fun g => g.val.toLinearMap
  let R := Algebra.adjoin ℚ (Set.range ev)
  have inR (a : G) : ev a ∈ R := Algebra.subset_adjoin (Set.mem_range_self a)
  have comm0 : ∀ f ∈ Set.range ev, ∀ g ∈ Set.range ev, f * g = g * f := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact congrArg ev (ab a b)
  have : IsMulCommutative R := Algebra.isMulCommutative_adjoin ℚ comm0
  have nz : NoZeroDivisors R := by
    constructor
    intro x y h
    have inv : ∀ g ∈ G, ∀ v ∈ x.val.ker, g v ∈ x.val.ker := by
      intro g hg v hv
      let r : R := ⟨ev ⟨g,hg⟩,inR _⟩
      change (x*r : R).val v = 0
      rw [mul_comm x r]
      change r.val (x.val v) = 0
      rw [LinearMap.mem_ker.mp hv,map_zero]
    rcases irr _ inv with ker | ker
    · right
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      have hy : y.val v ∈ x.val.ker := by
        change (x*y : R).val v = 0
        rw [h]; rfl
      rw [ker] at hy
      exact hy
    · exact Or.inl (Subtype.ext (LinearMap.ker_eq_top.mp ker))
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let f : G →* R :=
    { toFun := fun a => ⟨ev a, inR a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (LinearEquiv.ext fun v => congrArg (fun r : R => r.val v) hab)
  exact CyclotomicGap.cyc_dvd (V := V) f inj

end Short
end

/- RankTwo -/
section
namespace LowRank
open Matrix
open SongBlocks

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

private abbrev GL2 := GL (Fin 2) ℚ

theorem extendByInvolution {A : Type} [Group A] (H : Subgroup A) [Finite H]
    (r : A) (rr : r*r = 1) (conj : ∀ g ∈ H, r*g = g⁻¹*r) :
    ∃ K : Subgroup A, Finite K ∧ H ≤ K ∧ r ∈ K := by
  let K : Subgroup A :=
    { carrier := {x | x ∈ H ∨ ∃ h ∈ H, x = h*r}
      one_mem' := Or.inl H.one_mem
      mul_mem' := by
        rintro a b (ha|⟨x,hx,rfl⟩) (hb|⟨y,hy,rfl⟩)
        · exact Or.inl (H.mul_mem ha hb)
        · exact Or.inr ⟨a*y,H.mul_mem ha hy,(mul_assoc _ _ _).symm⟩
        · exact Or.inr ⟨x*b⁻¹,H.mul_mem hx (H.inv_mem hb),by rw [mul_assoc,conj b hb,mul_assoc]⟩
        · left
          rw [← mul_assoc,mul_assoc x r y,conj y hy,← mul_assoc,mul_assoc,rr,mul_one]
          exact H.mul_mem hx (H.inv_mem hy)
      inv_mem' := by
        rintro a (ha|⟨x,hx,rfl⟩)
        · exact Or.inl (H.inv_mem ha)
        · right
          have ri : r⁻¹ = r := inv_eq_of_mul_eq_one_right rr
          exact ⟨x,hx,by rw [_root_.mul_inv_rev,ri,conj x⁻¹ (H.inv_mem hx),inv_inv]⟩ }
  have hf : (K : Set A).Finite := by
    have h := Set.finite_coe_iff.mp (inferInstance : Finite H)
    exact (h.union (h.image (fun x => x*r))).subset (by
      rintro x (hx|⟨a,ha,rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨a,ha,rfl⟩)
  exact ⟨K,hf.to_subtype,fun _ hx => Or.inl hx,Or.inr ⟨1,H.one_mem,(one_mul r).symm⟩⟩

theorem gram (H : Subgroup GL2) [Finite H] :
    ∃ Q : Mat, 0 < Q 0 0 ∧ Q 1 0 = Q 0 1 ∧
      ∀ g ∈ H, g.valᵀ * Q * g.val = Q := by
  classical
  let _ := Fintype.ofFinite H
  let F (g : H) := g.val.valᵀ * g.val.val
  refine ⟨∑ g, F g, ?_, ?_, ?_⟩
  · rw [Matrix.sum_apply]
    apply Finset.sum_pos'
    · intro i _
      simp only [F,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · refine ⟨1,Finset.mem_univ _,?_⟩
      change 0 < ((1 : Mat)ᵀ * (1 : Mat)) 0 0
      simp
  · rw [Matrix.sum_apply,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
    ring
  · intro g hg
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight (⟨g,hg⟩ : H)) F)
    apply Finset.sum_congr rfl
    intro i _
    change _ = (i.val.val * g.val)ᵀ * (i.val.val * g.val)
    simp only [F, Matrix.transpose_mul, Matrix.mul_assoc]

private def reflM (s : ℚ) : Mat := !![1,s;0,-1]

private lemma square (s : ℚ) : reflM s * reflM s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflM,Matrix.mul_apply,Fin.sum_univ_two]

private lemma reflect (Q A : Mat) (hp : 0 < Q 0 0) (hs : Q 1 0 = Q 0 1)
    (h : Aᵀ * Q * A = Q) (hd : A.det = 1) :
    reflM (2 * Q 0 1 / Q 0 0) * A = A.adjugate * reflM (2 * Q 0 1 / Q 0 0) := by
  have ht : Aᵀ * Q = Q * A.adjugate := by
    calc
      _ = Aᵀ * Q * A * A.adjugate := by
        rw [Matrix.mul_assoc (Aᵀ * Q),Matrix.mul_adjugate,hd,one_smul,Matrix.mul_one]
      _ = _ := by rw [h]
  have hj := congrArg (fun M : Mat => M 0 0) ht
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,hs,
    Matrix.adjugate_fin_two] at hj
  have he : A 0 0 + (2 * Q 0 1 / Q 0 0) * A 1 0 = A 1 1 := by
    field_simp
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;>
    rw [← he] <;> ring

theorem gl2_extend (H : Subgroup GL2) [Finite H]
    (det : ∀ g ∈ H, GeneralLinearGroup.det g = 1) :
    ∃ K : Subgroup GL2, Finite K ∧ H < K := by
  obtain ⟨Q,hp,hs,h⟩ := gram H
  let s := 2 * Q 0 1 / Q 0 0
  let r : GL2 := ⟨reflM s,reflM s,square s,square s⟩
  have hr : r * r = 1 := Units.ext (square s)
  have hc (g) (hg : g ∈ H) : r*g = g⁻¹*r := by
    have hd : g.val.det = 1 := congrArg Units.val (det g hg)
    have hinv : (g⁻¹).val = g.val.adjugate := Units.inv_eq_of_mul_eq_one_right (by
      rw [Matrix.mul_adjugate,hd,one_smul])
    apply Units.ext
    change reflM s * g.val = (g⁻¹).val * reflM s
    rw [hinv]
    exact reflect Q g.val hp hs (h g hg) hd
  obtain ⟨K,fK,le,mem⟩ := extendByInvolution H r hr hc
  refine ⟨K,fK,le,fun kle => ?_⟩
  have bad : (reflM s).det = 1 := congrArg Units.val (det r (kle mem))
  norm_num [reflM,Matrix.det_fin_two] at bad

theorem rankTwo {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (dim : Module.finrank ℚ V = 2)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (maximal : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) : False := by
  obtain ⟨E,hE⟩ := coordinates dim
  let H := G.comap E.toMonoidHom
  have hf : Finite H := Finite.of_injective (fun x : H => (⟨E x.val,x.property⟩ : G))
    (by intro x y eq; exact Subtype.ext (E.injective (congrArg Subtype.val eq)))
  have hd (g) (hg : g ∈ H) : GeneralLinearGroup.det g = 1 := by
    rw [← hE]; exact det _ hg
  obtain ⟨K,hK,hlt⟩ := gl2_extend H hd
  let iso := K.equivMapOfInjective E.toMonoidHom E.injective
  have hGK : G ≤ K.map E.toMonoidHom := by
    have he : H.map E.toMonoidHom = G := Subgroup.map_comap_eq_self_of_surjective E.surjective G
    rw [← he]
    exact Subgroup.map_mono hlt.le
  have eq := maximal _ (Finite.of_equiv _ iso.toEquiv) hGK
  apply hlt.not_ge
  intro g hg
  change E g ∈ G
  rw [eq]
  exact ⟨g,hg,rfl⟩

end LowRank
end

/- Primitive -/
section
namespace LowRank
open Matrix
open SongBlocks

def HasBlocks {V : Type} [AddCommGroup V] [Module ℚ V]
    (G : Subgroup (V ≃ₗ[ℚ] V)) : Prop :=
  ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
    ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
      ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i))

def Doubles (d : ℕ) : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    Module.finrank ℚ V = d → 1 ≤ d →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G → (∀ g ∈ G, LinearEquiv.det g = 1) →
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2 * Nat.card G ≤ Nat.card K

theorem proper_double {G : Type*} [Group G] {H K : Subgroup G}
    [Finite K] (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  have lt : Nat.card H < Nat.card K := by
    change Nat.card ↥(H : Set G) < Nat.card ↥(K : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard (show (H : Set G) ⊂ (K : Set G) from h) (Set.toFinite _)
  obtain ⟨j, hj⟩ := Subgroup.card_dvd_of_le h.le
  have two : 2 ≤ j := by
    by_contra! lesser
    interval_cases j <;> simp_all
  rw [hj, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ two

end LowRank
end

/- Blocks -/
section
namespace LowRank
open Matrix
open SongBlocks

theorem odd_not_maximal {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (odd : Odd (Module.finrank ℚ V))
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (maximal : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) : False := by
  let n := Module.finrank ℚ V
  obtain ⟨E,hE⟩ := coordinates (V := V) (n := n) rfl
  let sc := Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom
  have comm (g : G) (u : ℤˣ) : Commute (G.subtype g) (E (sc u)) := by
    have h := (SongDeterminant.sc_comm (E.symm g.val) u).map E.toMonoidHom
    change Commute (E (E.symm g.val)) (E (sc u)) at h
    rw [E.apply_symm_apply] at h
    exact h
  let f := G.subtype.noncommCoprod (E.toMonoidHom.comp sc) comm
  have eq : G = f.range := by
    apply maximal _ (Set.finite_range _).to_subtype
    intro g hg
    exact ⟨(⟨g,hg⟩,1),by simp [f, MonoidHom.noncommCoprod_apply]⟩
  have m : E (sc (-1)) ∈ G := by
    rw [eq]
    exact ⟨(1,-1),by simp [f,MonoidHom.noncommCoprod_apply]⟩
  have bad := det _ m
  rw [hE,show GeneralLinearGroup.det (sc (-1)) = -1 from
    SongDeterminant.det_sc_neg odd] at bad
  exact absurd bad (by decide)

end LowRank
end

/- Conjugation -/
section
namespace Short

theorem aut_index {G : Type} [Group G] (A : Subgroup G) [A.Normal] [Finite A] [IsCyclic A] :
    (MulAut.conjNormal (H := A)).ker.index ≤ (Nat.card A).totient := by
  rw [Subgroup.index_ker, ← IsCyclic.card_mulAut A]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end Short
end

/- LatticeAction -/
section
namespace FreeJordan
open Module Matrix
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {n : ℕ}

private theorem stable_lattice (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    ∃ L : Submodule ℤ V, Module.Finite ℤ L ∧ Module.Free ℤ L ∧ finrank ℤ L = n ∧
      ∀ g : G, ∀ x ∈ L, g.val x ∈ L := by
  classical
  let b := Module.finBasisOfFinrankEq ℚ V hn
  let v : G × Fin n → V := fun gi => gi.1.val (b gi.2)
  let L := Submodule.span ℤ (Set.range v)
  have stable (g : G) : L ≤ L.comap (g.val.toLinearMap.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k,i⟩,rfl⟩
    exact Submodule.subset_span (s := Set.range v) ⟨(g*k,i),rfl⟩
  have mem (i : Fin n) : b i ∈ L :=
    Submodule.subset_span ⟨(1,i),rfl⟩
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range v)
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans ℚ
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  refine ⟨L,inferInstance,inferInstance,le_antisymm ?_ ?_,fun g _ hx => stable g hx⟩
  · let c := Module.finBasis ℤ L
    have li : LinearIndependent ℚ (L.subtype ∘ c) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mp
        (c.linearIndependent.map' L.subtype L.ker_subtype)
    simpa [hn] using li.fintype_card_le_finrank
  · let w : Fin n → L := fun i => ⟨b i,mem i⟩
    have li : LinearIndependent ℤ w := LinearIndependent.of_comp L.subtype
      ((LinearIndependent.iff_fractionRing ℤ ℚ).mpr b.linearIndependent)
    simpa using li.fintype_card_le_finrank

theorem integral_action (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    ∃ f : G →* GL (Fin n) ℤ, Function.Injective f ∧
      ((∀ g ∈ G, LinearEquiv.det g = 1) → ∀ x : G, GeneralLinearGroup.det (f x) = 1) := by
  classical
  obtain ⟨L,fin,free,rank,stable⟩ := stable_lattice hn G
  let b := Module.finBasisOfFinrankEq ℤ L rank
  have li : LinearIndependent ℚ (L.subtype ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' L.subtype L.ker_subtype)
  have sz : Fintype.card (Fin n) = finrank ℚ V := by simp [hn]
  let B := basisOfLinearIndependentOfCardEqFinrank' _ li sz
  have same (i : Fin n) : B i = (b i).val :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ li sz) i
  have coords (i : Fin n) (x : L) :
      algebraMap ℤ ℚ (b.repr x i) = B.repr x.val i := by
    have h : (Algebra.linearMap ℤ ℚ).comp (b.coord i) =
        ((B.coord i).restrictScalars ℤ).comp L.subtype := by
      apply b.ext
      intro j
      change algebraMap ℤ ℚ (b.repr (b j) i) = B.repr (b j).val i
      rw [← same,b.repr_self_apply,B.repr_self_apply]
      split <;> simp
    exact DFunLike.congr_fun h x
  let r : G →* Module.End ℤ L :=
    { toFun := fun g => (g.val.toLinearMap.restrictScalars ℤ).restrict (stable g)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let M : G →* Matrix (Fin n) (Fin n) ℤ :=
    { toFun := fun g => LinearMap.toMatrix b b (r g)
      map_one' := by rw [map_one,LinearMap.toMatrix_one]
      map_mul' := by intro g h; rw [map_mul,LinearMap.toMatrix_mul] }
  have matrices (g : G) :
      (algebraMap ℤ ℚ).mapMatrix (M g) = LinearMap.toMatrix B B g.val.toLinearMap := by
    ext i j
    change algebraMap ℤ ℚ ((LinearMap.toMatrix b b (r g)) i j) = _
    rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,coords,same]
    rfl
  refine ⟨M.toHomUnits,?_,?_⟩
  · intro g h eq
    have e : M g = M h := congrArg Units.val eq
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply (LinearMap.toMatrix B B).injective
    rw [← matrices,← matrices,e]
  · intro det g
    apply Units.ext
    change (M g).det = 1
    apply IsFractionRing.injective ℤ ℚ
    rw [RingHom.map_det,matrices,LinearMap.det_toMatrix,← LinearEquiv.coe_det,
      det g.val g.property,map_one]
    rfl

end FreeJordan
end

/- OddReduction -/
section
namespace FreeJordan
open Matrix

private theorem second_order {R : Type} [Ring R] (x : R) (a : ℕ) :
    ∃ y : R, (1+x)^a = 1 + a • x + a.choose 2 • (x*x) + (x*x*x)*y := by
  induction a with
  | zero => exact ⟨0,by simp⟩
  | succ a ih =>
    obtain ⟨y,hy⟩ := ih
    refine ⟨y + a.choose 2 • (1 : R) + y*x,?_⟩
    rw [pow_succ,hy,Nat.choose_succ_succ,Nat.choose_one_right]
    simp only [add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,
      mul_assoc,Nat.succ_eq_add_one,add_smul,one_smul]
    abel

variable {n p : ℕ}

private theorem relation (pp : p.Prime) (hp : 3 ≤ p)
    (X B : Matrix (Fin n) (Fin n) ℤ) (base : X = p • B)
    {q : ℕ} (hq : q.Prime) (power : (1+X)^q = 1) :
    ∃ r : ℕ, Nat.Coprime p r ∧ ∃ Y : Matrix (Fin n) (Fin n) ℤ, r • X = X*X*Y := by
  obtain ⟨Y,e⟩ := second_order X q
  have h : q • X + q.choose 2 • (X*X) + X*X*X*Y = 0 := by
    apply add_left_cancel (a := (1 : Matrix (Fin n) (Fin n) ℤ))
    rw [← add_assoc,← add_assoc,← e,power,add_zero]
  by_cases eq : p = q
  · subst q
    obtain ⟨a,ha⟩ := pp.dvd_choose_self (by decide : 2 ≠ 0) (by omega)
    have cubic : X*X*X*Y = p • (X*X*B*Y) := by
      rw [← smul_mul_assoc,← mul_smul_comm,← base]
    rw [ha,mul_smul,cubic,← smul_add,← smul_add] at h
    have small : X + a • (X*X) + X*X*B*Y = 0 := by
      ext i j
      have t := congrArg (fun m : Matrix (Fin n) (Fin n) ℤ => m i j) h
      rw [Matrix.smul_apply,nsmul_eq_mul,Matrix.zero_apply] at t
      exact (mul_eq_zero.mp t).resolve_left (by exact_mod_cast pp.ne_zero)
    refine ⟨1,Nat.coprime_one_right _, -(a • 1 + B*Y),?_⟩
    rw [one_smul,mul_neg,mul_add,mul_smul_comm,mul_one,← mul_assoc]
    rw [add_assoc] at small
    exact eq_neg_of_add_eq_zero_left small
  refine ⟨q,(Nat.coprime_primes pp hq).mpr eq, -(q.choose 2 • 1 + X*Y),?_⟩
  rw [mul_neg,mul_add,mul_smul_comm,mul_one,← mul_assoc]
  rw [add_assoc] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem all_powers (X B Y : Matrix (Fin n) (Fin n) ℤ) (base : X = p • B)
    {r : ℕ} (hr : Nat.Coprime p r) (rel : r • X = X*X*Y) (k : ℕ) :
    ∃ T : Matrix (Fin n) (Fin n) ℤ, X = p^k • T := by
  induction k with
  | zero => exact ⟨X,by simp⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    have e : r • X = p^(k+1) • (T*B*Y) := by
      rw [pow_succ,mul_smul,← smul_mul_assoc,← smul_mul_assoc,
        ← mul_smul_comm p,← base,← smul_mul_assoc,← hT]
      exact rel
    have d (i j : Fin n) : ((p^(k+1) : ℕ) : ℤ) ∣ X i j := by
      have t := congrArg (fun m : Matrix (Fin n) (Fin n) ℤ => m i j) e
      rw [Matrix.smul_apply,Matrix.smul_apply,nsmul_eq_mul,nsmul_eq_mul] at t
      have a : ((p^(k+1) : ℕ) : ℤ) ∣ (r : ℤ) * X i j := ⟨_,t⟩
      rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at a
      exact Int.natCast_dvd.mpr ((hr.pow_left _).dvd_of_dvd_mul_left a)
    choose U hu using d
    refine ⟨Matrix.of U,?_⟩
    ext i j
    rw [Matrix.smul_apply,nsmul_eq_mul]
    exact hu i j

theorem odd_prime_kernel [Fact p.Prime] (hp : 3 ≤ p) (A : GL (Fin n) ℤ)
    (red : GeneralLinearGroup.map (Int.castRingHom (ZMod p)) A = 1)
    {q : ℕ} (hq : q.Prime) (ha : A^q = 1) : A = 1 := by
  let X := A.val - 1
  have hx : 1+X = A.val := add_sub_cancel _ _
  have power : (1+X)^q = 1 := by
    rw [hx,← Units.val_pow_eq_pow_val,ha]
    rfl
  have d (i j : Fin n) : (p : ℤ) ∣ X i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have h := congrArg (fun a : GL (Fin n) (ZMod p) => a.val i j) red
    change (A.val i j : ZMod p) = (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j at h
    change (((A.val - 1) i j : ℤ) : ZMod p) = 0
    rw [Matrix.sub_apply,Int.cast_sub,h,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  choose B hB using d
  have base : X = p • Matrix.of B := by
    ext i j
    rw [Matrix.smul_apply,nsmul_eq_mul]
    exact hB i j
  obtain ⟨r,hr,Y,hY⟩ := relation (Fact.out : p.Prime) hp X _ base hq power
  have zero : X = 0 := by
    ext i j
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (X i j).natAbs (show 1 < p by omega)
    obtain ⟨T,hT⟩ := all_powers X _ Y base hr hY k
    have t := congrArg (fun m : Matrix (Fin n) (Fin n) ℤ => m i j) hT
    rw [Matrix.smul_apply,nsmul_eq_mul] at t
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show ((p^k : ℕ) : ℤ) ∣ X i j from ⟨_,t⟩) (by simpa)
  exact Units.ext (sub_eq_zero.mp zero)

theorem odd_reduction [Fact p.Prime] (hp : 3 ≤ p)
    {G : Type} [Group G] [Finite G] (f : G →* GL (Fin n) ℤ) (inj : Function.Injective f) :
    Function.Injective ((GeneralLinearGroup.map (Int.castRingHom (ZMod p))).comp f) := by
  let F := (GeneralLinearGroup.map (Int.castRingHom (ZMod p))).comp f
  apply (MonoidHom.ker_eq_bot_iff F).mp
  by_contra ne
  have big : 1 < Nat.card F.ker :=
    Finite.one_lt_card_iff_nontrivial.mpr (F.ker.nontrivial_iff_ne_bot.mpr ne)
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd big.ne'
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' q dv
  have e : x^q = 1 := hx ▸ pow_orderOf_eq_one x
  have he : f x.val ^ q = 1 := by
    rw [← map_pow,← Subgroup.coe_pow,e,Subgroup.coe_one,map_one]
  have one : x = 1 := by
    apply Subtype.ext
    apply inj
    rw [Subgroup.coe_one,map_one]
    exact odd_prime_kernel hp _ (MonoidHom.mem_ker.mp x.property) hq he
  rw [one, orderOf_one] at hx
  exact hq.ne_one hx.symm

end FreeJordan
end

/- GLOrder -/
section
namespace FreeJordan
open Matrix

def glOrder (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => glOrder q n * q^n * (q^(n+1)-1)

theorem gl_prod (q n : ℕ) :
    glOrder q n = ∏ i ∈ Finset.range n, (q^n - q^i) := by
  induction n with
  | zero => simp [glOrder]
  | succ n ih =>
    rw [glOrder,ih,Finset.prod_range_succ']
    simp only [pow_succ, pow_zero, ← Nat.mul_sub_right_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]

theorem gl_card (q n : ℕ) [Fact q.Prime] :
    Nat.card (GL (Fin n) (ZMod q)) = glOrder q n := by
  rw [Matrix.card_GL_field, ZMod.card, gl_prod,Finset.prod_range]

theorem gl_pos {q : ℕ} (n : ℕ) [Fact q.Prime] : 0 < glOrder q n := by
  rw [← gl_card]
  exact Nat.card_pos

end FreeJordan
end

/- RationalOrder -/
section
namespace FreeJordan
open Module Matrix
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {n : ℕ}

theorem rational_order (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    Nat.card G ∣ glOrder p n := by
  obtain ⟨f,inj,_⟩ := integral_action hn G
  rw [← gl_card]
  exact Subgroup.card_dvd_of_injective _ (odd_reduction hp f inj)

end FreeJordan
end

/- Valuations -/
section
namespace FreeJordan

theorem valuation_step {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : ¬ p ∣ q) (n : ℕ) :
    padicValNat p (glOrder q (n+1)) = padicValNat p (glOrder q n) + padicValNat p (q^(n+1)-1) := by
  have h : 1 < q := (Fact.out : q.Prime).one_lt
  have hh : q^(n+1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ h (by omega))
  rw [glOrder, padicValNat.mul (mul_ne_zero (gl_pos n).ne' (by positivity)) hh,
    padicValNat.mul (gl_pos n).ne' (by positivity),padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd hp,mul_zero,add_zero]

private theorem mod_rem {p q e : ℕ} (h : q^e ≡ 1 [MOD p]) (n : ℕ) :
    q^n ≡ q^(n%e) [MOD p] := by
  have z := (h.pow (n/e)).mul_left (q^(n%e))
  rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at z

private theorem floor_succ {e n : ℕ} (he : 0 < e) :
    (e ∣ n+1 → (n+1)/e = n/e+1) ∧ (¬ e ∣ n+1 → (n+1)/e = n/e) := by
  have a := Nat.mod_lt n he
  have eq : n+1 = n%e+1 + e*(n/e) := by have := Nat.mod_add_div n e; omega
  have d : (n+1)/e = (n%e+1)/e + n/e := by
    conv => lhs; rw [eq,Nat.add_mul_div_left _ _ he]
  have md : (n+1)%e = (n%e+1)%e := by
    conv => lhs; rw [eq,Nat.add_mul_mod_self_left]
  simp only [Nat.dvd_iff_mod_eq_zero,md,d]
  by_cases h : n%e+1 = e
  · rw [h,Nat.div_self he,Nat.mod_self]; omega
  · rw [Nat.div_eq_of_lt (show n%e+1 < e by omega),Nat.mod_eq_of_lt (show n%e+1 < e by omega)]
    omega

theorem gl_odd {p q e : ℕ} [Fact p.Prime] [Fact q.Prime]
    (op : Odd p) (cop : ¬ p ∣ q) (he : 0 < e) (start : p ∣ q^e-1) (last : ¬ p^2 ∣ q^e-1)
    (primitive : ∀ j, 0 < j → j < e → ¬ q^j ≡ 1 [MOD p]) (n : ℕ) :
    padicValNat p (glOrder q n) = n/e + padicValNat p (n/e).factorial := by
  have hq := (Fact.out : q.Prime).one_lt
  have top := Nat.one_lt_pow he.ne' hq
  have prime := (Nat.modEq_iff_dvd' top.le).mpr start
  have step : padicValNat p (q^e-1) = 1 := by
    have nz := Nat.sub_ne_zero_of_lt top
    have lo := (padicValNat_dvd_iff_le (p := p) (n := 1) nz).mp (by simpa using start)
    have hi := mt (padicValNat_dvd_iff_le nz).mpr last
    omega
  induction n with
  | zero => simp [glOrder]
  | succ n ih =>
    rw [valuation_step cop,ih]
    by_cases dv : e ∣ n+1
    · have eq := (floor_succ (n:=n) he).1 dv
      have mul : e*(n/e+1) = n+1 := by rw [← eq,Nat.mul_div_cancel' dv]
      have r := padicValNat.pow_sub_pow op top start (fun h => cop
        ((Fact.out : p.Prime).dvd_of_dvd_pow h)) (Nat.succ_ne_zero (n/e))
      rw [← pow_mul,mul,one_pow,step] at r
      rw [eq,Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero (n/e)) (Nat.factorial_ne_zero _),r]
      simp only [Nat.succ_eq_add_one] at *
      omega
    · have nd : ¬ p ∣ q^(n+1)-1 := by
        intro h
        have congr := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ q (by omega))).mpr h
        rw [Nat.dvd_iff_mod_eq_zero] at dv
        exact primitive _ (Nat.pos_of_ne_zero dv) (Nat.mod_lt _ he)
          ((mod_rem prime.symm (n+1)).symm.trans congr.symm)
      rw [padicValNat.eq_zero_of_not_dvd nd, (floor_succ (n:=n) he).2 dv,add_zero]

end FreeJordan
end

/- MinkowskiOdd -/
section
namespace FreeJordan
open Module

private theorem root_prime (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ ∀ j : ℕ, q^j ≡ 1 [MOD p^2] → p*(p-1) ∣ j := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have := ZMod.isCyclic_units_of_prime_pow p hp odd 2
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod (p^2))ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by decide),show 2-1 = 1 by decide,pow_one] at ha
  obtain ⟨q,large,prime,eq⟩ := Nat.forall_exists_prime_gt_and_modEq p
    (pow_ne_zero 2 hp.ne_zero) (ZMod.val_coe_unit_coprime a)
  refine ⟨q,prime,large,fun j hj => ?_⟩
  rw [← ha,orderOf_dvd_iff_pow_eq_one]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((eq.pow j).symm.trans hj)
  rw [Nat.cast_pow,ZMod.natCast_zmod_val,Nat.cast_one] at h
  exact h

theorem sharp_reduction {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ ∀ n : ℕ,
    padicValNat p (glOrder q n) = n/(p-1) + padicValNat p (n/(p-1)).factorial := by
  obtain ⟨q,hq,lt,full⟩ := root_prime p hp odd
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have pp := hp.one_lt
  have pq := hq.one_lt
  have op := hp.odd_of_ne_two odd
  have co : ¬ p ∣ q := fun dv => ((Nat.dvd_prime hq).mp dv).elim hp.ne_one lt.ne
  have e := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr co).symm
  refine ⟨q,hq,by omega,gl_odd op co (by omega : 0 < p-1)
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).mp e.symm) ?_ ?_⟩
  · intro dv
    have big := Nat.le_of_dvd (by omega : 0 < p-1)
      (full _ ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).mpr dv).symm)
    have h := Nat.mul_lt_mul_of_pos_right pp (show 0 < p-1 by omega)
    rw [one_mul] at h
    exact h.not_ge big
  intro j pos small he
  have high := Nat.one_lt_pow pos.ne' pq
  have d := (Nat.modEq_iff_dvd' high.le).mp he.symm
  have h := padicValNat.pow_sub_pow op high d (fun t => co (hp.dvd_of_dvd_pow t)) hp.ne_zero
  rw [one_pow,padicValNat.self pp] at h
  have a := (padicValNat_dvd_iff_le (p:=p) (n:=1) (Nat.sub_ne_zero_of_lt high)).mp
    (by simpa using d)
  have b : p^2 ∣ (q^j)^p-1 :=
    (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hp.ne_zero high))).mpr (by omega)
  rw [← pow_mul] at b
  have dj := full (j*p) ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).mpr b).symm
  rw [Nat.mul_comm p] at dj
  exact small.not_ge (Nat.le_of_dvd pos (Nat.dvd_of_mul_dvd_mul_right hp.pos dj))

theorem minkowski_odd {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {n : ℕ} (hn : finrank ℚ V = n) (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    (Nat.card G).factorization p ≤ n/(p-1) + padicValNat p (n/(p-1)).factorial := by
  obtain ⟨q,hq,large,eq⟩ := sharp_reduction hp odd
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, ← eq]
  exact (padicValNat_dvd_iff_le (gl_pos n).ne').mp
    (pow_padicValNat_dvd.trans (rational_order hn G q large))

end FreeJordan
end

/- TwoSplit -/
section
namespace FreeJordan
open Module SongBlocks

def TwoBoundSplit (m : ℕ) : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    finrank ℚ V = m → 1 ≤ m → ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G → IsPGroup 2 G →
      Nat.card G ≤ 2^(m + padicValNat 2 m.factorial)

private theorem two_split_arithmetic (r s : ℕ) :
    2^(r + padicValNat 2 r.factorial) * 2^(s + padicValNat 2 s.factorial) ≤
      2^(r+s + padicValNat 2 (r+s).factorial) := by
  have h : padicValNat 2 r.factorial + padicValNat 2 s.factorial ≤
      padicValNat 2 (r+s).factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (r+s))).mp
    rw [pow_add]
    exact (mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add r s)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem two_split {n : ℕ} (ih : ∀ m : ℕ, m < n → TwoBoundSplit m)
    {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hn : finrank ℚ V = n) (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (red : ¬ ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤) :
    Nat.card G ≤ 2^(n + padicValNat 2 n.factorial) := by
  push Not at red
  obtain ⟨P,hP,ne,nt⟩ := red
  obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
  obtain ⟨f,hf⟩ := restrict_group G P hP
  obtain ⟨g,hg⟩ := restrict_group G Q hQ
  have fa : Finite f.range := (Set.finite_range f).to_subtype
  have fb : Finite g.range := (Set.finite_range g).to_subtype
  let F : G → f.range × g.range := fun x => (f.rangeRestrict x,g.rangeRestrict x)
  have inj : Function.Injective F := by
    intro x y h
    have ex : f x = f y := congrArg (fun a : f.range × g.range => a.1.val) h
    have ey : g x = g y := congrArg (fun a : f.range × g.range => a.2.val) h
    apply Subtype.ext
    ext v
    obtain ⟨⟨p,q⟩,rfl⟩ := (P.prodEquivOfIsCompl Q hq).surjective v
    change x.val (p.val + q.val) = y.val (p.val + q.val)
    rw [map_add,map_add,← hf,← hf y,← hg,← hg y,ex,ey]
  have pl := Submodule.one_le_finrank_iff.mpr ne
  have pu := Submodule.finrank_lt nt
  have hd := (Submodule.finrank_add_eq_of_isCompl hq).trans hn
  have a := ih (finrank ℚ P) (by omega) P rfl pl f.range fa
    (pg.of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  have b := ih (finrank ℚ Q) (by omega) Q rfl (by omega) g.range fb
    (pg.of_surjective g.rangeRestrict g.rangeRestrict_surjective)
  have c := Nat.card_le_card_of_injective F inj
  rw [Nat.card_prod] at c
  exact (c.trans (Nat.mul_le_mul a b)).trans (by rw [← hd]; exact two_split_arithmetic _ _)

end FreeJordan
end

/- TwoBlocks -/
section
namespace FreeJordan
open Module SongBlocks

def TwoBound (m : ℕ) : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    finrank ℚ V = m → 1 ≤ m → ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G →
      IsPGroup 2 G → Nat.card G ≤ 2^(m + padicValNat 2 m.factorial)

theorem block_factorial_dvd (t u : ℕ) (hu : 0 < u) :
    t.factorial * u.factorial^t ∣ (t*u).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    have dc : (t+1) ∣ (t*u+u).choose u := by
      rw [← Nat.succ_mul, Nat.choose_mul_right hu.ne']
      exact Nat.dvd_mul_right _ _
    rw [Nat.succ_mul, ← Nat.add_choose_mul_factorial_mul_factorial (t*u) u,
      Nat.factorial_succ t, pow_succ]
    have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul dc ih) (dvd_refl u.factorial)
    rwa [← mul_assoc (t+1) t.factorial, mul_assoc ((t+1)*t.factorial)] at h

theorem two_card_iff {n : ℕ} {X : Type} [Group X] [Finite X] (pg : IsPGroup 2 X) :
    Nat.card X ≤ 2^(n + padicValNat 2 n.factorial) ↔ Nat.card X ∣ 2^n * n.factorial := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp pg
  have hp := Nat.factorial_pos n
  rw [hk, Nat.pow_le_pow_iff_right (by decide : 1 < 2), padicValNat_dvd_iff_le (by positivity),
    padicValNat.mul (by positivity) hp.ne', padicValNat.prime_pow]

variable {V U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

theorem rational_lifts {t : ℕ} (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t)
    (move : ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a : U ≃ₗ[ℚ] U,
      ∀ x : V, e (g x) i = a (e x (σ i)))
    (tr : ∀ i, ∃ g ∈ G, ∃ a : U ≃ₗ[ℚ] U, ∀ x : V, e (g x) j = a (e x i)) :
    ∃ (d : V ≃ₗ[ℚ] (Fin t → U)) (A : Subgroup (U ≃ₗ[ℚ] U)), Finite A ∧
      (∀ a : A, ∃ g : G, ∀ x, e (g.val x) j = a.val (e x j)) ∧
      ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a ∈ A, ∀ x : V, d (g x) i = a (d x (σ i)) := by
  classical
  let A : Subgroup (U ≃ₗ[ℚ] U) :=
    { carrier := {a | ∃ g ∈ G, ∀ x : V, e (g x) j = a (e x j)}
      one_mem' := ⟨1,G.one_mem,fun _ => rfl⟩
      mul_mem' := by
        rintro a b ⟨g,hg,h⟩ ⟨k,hk,h'⟩
        exact ⟨g*k,G.mul_mem hg hk,fun x => by rw [LinearEquiv.mul_apply,h,h',LinearEquiv.mul_apply]⟩
      inv_mem' := by
        rintro a ⟨g,hg,h⟩
        refine ⟨g⁻¹,G.inv_mem hg,fun x => ?_⟩
        change e (g.symm x) j = a.symm (e x j)
        rw [LinearEquiv.eq_symm_apply,← h,LinearEquiv.apply_symm_apply] }
  have ex (a : A) : ∃ g : G, ∀ x, e (g.val x) j = a.val (e x j) := by
      obtain ⟨g,hg,h⟩ := a.property
      exact ⟨⟨g,hg⟩,h⟩
  have fa : Finite A := by
    choose g hg using ex
    apply Finite.of_injective g
    intro a b he
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have h := hg a (e.symm fun _ => x)
    rw [he,hg b,e.apply_symm_apply] at h
    exact h.symm
  choose r hr b hb using tr
  let d := e.trans (LinearEquiv.piCongrRight b)
  have hd (x) (i) : d x i = e (r i x) j := (hb i x).symm
  refine ⟨d,A,fa,ex,?_⟩
  intro g hg
  obtain ⟨σ,hσ⟩ := move g hg
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hσ i
  let c := (b (σ i)).symm.trans (a.trans (b i))
  have hc (x : V) : d (g x) i = c (d x (σ i)) := by
    change b i (e (g x) i) = b i (a ((b (σ i)).symm (b (σ i) (e x (σ i)))))
    rw [ha,LinearEquiv.symm_apply_apply]
  refine ⟨c,?_,hc⟩
  refine ⟨r i * (g * (r (σ i))⁻¹),G.mul_mem (hr i) (G.mul_mem hg (G.inv_mem (hr _))),?_⟩
  intro x
  have h := hc ((r (σ i)).symm x)
  rw [hd,hd,LinearEquiv.apply_symm_apply] at h
  exact h

theorem block_two {t : ℕ} (G : Subgroup (V ≃ₗ[ℚ] V)) (pg : IsPGroup 2 G)
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t) (A : Subgroup (U ≃ₗ[ℚ] U))
    (lifts : ∀ a : A, ∃ g : G, ∀ x, e (g.val x) j = a.val (e x j)) :
    IsPGroup 2 A := by
  intro a
  obtain ⟨g,act⟩ := lifts a
  obtain ⟨k,hk⟩ := pg g
  have powers (n : ℕ) (x : V) : e ((g^n : G).val x) j = (a^n : A).val (e x j) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change e (g.val ((g^n : G).val x)) j = a.val ((a^n : A).val (e x j))
      rw [act,ih]
  refine ⟨k,?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  have h := powers (2^k) (e.symm (fun _ => y))
  rw [hk,e.apply_symm_apply] at h
  change e (e.symm (fun _ => y)) j = _ at h
  rw [e.apply_symm_apply] at h
  exact h.symm

theorem two_blocks {n : ℕ} (ih : ∀ m : ℕ, m < n → TwoBound m)
    [FiniteDimensional ℚ V] (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (im : LowRank.HasBlocks G) : Nat.card G ≤ 2^(n + padicValNat 2 n.factorial) := by
  obtain ⟨t,u,ht,hu,e,move⟩ := im
  have dim : n = t*u := by
    rw [← hn,e.finrank_eq,Module.finrank_pi_fintype]
    simp
  have : Nontrivial (Fin u → ℚ) := Module.finrank_pos_iff.mp
    (show 0 < finrank ℚ (Fin u → ℚ) by simpa)
  let j : Fin t := ⟨0,by omega⟩
  obtain ⟨d,A,fa,lifts,act⟩ := rational_lifts G e j move (transitive_blocks G ir e j move)
  have pa := block_two G pg e j A lifts
  have small := ih u (by nlinarith) (Fin u → ℚ) (by simp) hu A fa pa
  have dv := (two_card_iff pa).mp small
  obtain ⟨K,fK,size,mem⟩ := wreath d A
  have sub : G ≤ K := fun g hg => mem g (act g hg)
  apply (two_card_iff pg).mpr
  apply (Subgroup.card_dvd_of_le sub).trans
  rw [size,dim]
  apply (Nat.mul_dvd_mul (dvd_refl t.factorial) (pow_dvd_pow_of_dvd dv t)).trans
  rw [mul_pow, ← pow_mul, Nat.mul_comm u t, Nat.mul_left_comm t.factorial]
  exact Nat.mul_dvd_mul (dvd_refl _) (block_factorial_dvd t u hu)

end FreeJordan
end

/- TwoPrimitive -/
section
namespace FreeJordan
open Subgroup Module

private theorem central_element {Q : Type} [Group Q] [Finite Q] (pg : IsPGroup 2 Q)
    (D : Subgroup Q) [D.Normal] (nt : D ≠ ⊥) :
    ∃ z : Q, z ∈ D ∧ z ∈ center Q ∧ z ≠ 1 := by
  let : MulAction Q D := MulAction.compHom D (MulAut.conjNormal (H := D))
  have nontriv : Nontrivial D := D.nontrivial_iff_ne_bot.mpr nt
  obtain ⟨k,pos,eq⟩ := (pg.to_subgroup D).nontrivial_iff_card.mp nontriv
  have dvd : 2 ∣ Nat.card D := eq.symm ▸ dvd_pow_self 2 pos.ne'
  have fixed : (1 : D) ∈ MulAction.fixedPoints Q D := by
    intro q
    exact map_one (MulAut.conjNormal (H := D) q)
  obtain ⟨b,hb,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point D dvd fixed
  refine ⟨b.val,b.property,mem_center_iff.mpr ?_,fun e => ne (Subtype.ext e.symm)⟩
  intro q
  apply mul_inv_eq_iff_eq_mul.mp
  exact congrArg D.subtype (hb q)

private theorem lift_abelian {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    (ab : ∀ x y : A, x*y = y*x) (x : G) (cx : x ∈ centralizer (A : Set G))
    (z : G ⧸ A) (hz : QuotientGroup.mk' A x = z) (c : z ∈ center (G ⧸ A)) (ne : z ≠ 1) :
    ∃ B : Subgroup G, B.Normal ∧ (∀ u v : B, u*v = v*u) ∧ A < B := by
  let π := QuotientGroup.mk' A
  let B := (zpowers z).comap π
  have nc : (zpowers z).Normal := by
    constructor
    intro y hy g
    have cen := mem_center_iff.mp ((zpowers_le.mpr c) hy) g
    rwa [cen,mul_assoc,mul_inv_cancel,mul_one]
  have le : A ≤ B := by
    intro a ha
    change π a ∈ zpowers z
    have e : π a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
    rw [e]
    exact one_mem _
  have xmem : x ∈ B := by
    change QuotientGroup.mk' A x ∈ zpowers z
    rw [hz]
    exact mem_zpowers_iff.mpr ⟨1,zpow_one _⟩
  have factor (y : B) : ∃ a ∈ A, ∃ k : ℤ, y.val = a*x^k := by
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp (show π y.val ∈ zpowers z from y.property)
    refine ⟨y.val*(x^k)⁻¹,?_,k,by group⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change π _ = 1
    rw [map_mul,map_inv,map_zpow, show π x = z from hz,hk,mul_inv_cancel]
  refine ⟨B,nc.comap π,?_,lt_of_le_not_ge le ?_⟩
  · intro u v
    obtain ⟨a,ha,i,iu⟩ := factor u
    obtain ⟨b,hb,j,jv⟩ := factor v
    apply Subtype.ext
    change u.val*v.val = v.val*u.val
    rw [iu,jv]
    have ac : Commute a x := mem_centralizer_iff.mp cx _ ha
    have bc : Commute b x := mem_centralizer_iff.mp cx _ hb
    have amb : Commute a b := congrArg A.subtype (ab ⟨a,ha⟩ ⟨b,hb⟩)
    exact (amb.mul_right (ac.zpow_right j)).mul_left
      ((bc.zpow_right i).symm.mul_right (((Commute.refl x).zpow_left i).zpow_right j))
  · intro rev
    exact ne (hz.symm.trans ((QuotientGroup.eq_one_iff _).mpr (rev xmem)))

theorem full_centralizer {G : Type} [Group G] [Finite G] (pg : IsPGroup 2 G) :
    ∃ A : Subgroup G, A.Normal ∧ (∀ u v : A, u*v = v*u) ∧ centralizer (A : Set G) ≤ A := by
  let S : Set (Subgroup G) := {A | A.Normal ∧ ∀ u v : A, u*v = v*u}
  have ex : S.Nonempty := ⟨⊥,inferInstance,fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨A,⟨na,ab⟩,maximal⟩ := (Set.toFinite S).exists_maximal ex
  refine ⟨A,na,ab,?_⟩
  let π := QuotientGroup.mk' A
  let C := centralizer (A : Set G)
  let D := C.map π
  have nC : C.Normal := Subgroup.normal_centralizer
  have nD : D.Normal := nC.map π (QuotientGroup.mk'_surjective A)
  have bot : D = ⊥ := by
    by_contra nt
    obtain ⟨z,hz,cz,ne⟩ := central_element (pg.to_quotient A) D nt
    obtain ⟨x,cx,hx⟩ := hz
    obtain ⟨B,nb,b,lt⟩ := lift_abelian A ab x cx z hx cz ne
    exact lt.not_ge (maximal (show B ∈ S from ⟨nb,b⟩) lt.le)
  intro x hx
  have mem : π x ∈ D := ⟨x,hx,rfl⟩
  rw [bot] at mem
  exact (QuotientGroup.eq_one_iff _).mp (Subgroup.mem_bot.mp mem)

private theorem degree_count {s n : ℕ} (one : 1 ≤ n)
    (div : (2^s : ℕ).totient ∣ n) :
    2^s * (2^s : ℕ).totient ≤ 2^(n + padicValNat 2 n.factorial) := by
  cases s with
  | zero =>
    rw [pow_zero,Nat.totient_one,one_mul]
    exact Nat.one_le_pow _ _ (by decide)
  | succ k =>
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 2),
      show 2-1=1 by decide,mul_one] at div ⊢
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    by_cases z : k = 0
    · omega
    have h := (Nat.mul_le_pow (by decide : 2 ≠ 1) k).trans (Nat.le_of_dvd one div)
    have two : 2 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
    have pos := (padicValNat_dvd_iff_le (p := 2) (n := 1) (Nat.factorial_ne_zero n)).mp
      (by simpa using two)
    omega

theorem two_primitive {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {n : ℕ} (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (pr : ¬ LowRank.HasBlocks G) :
    Nat.card G ≤ 2^(n + padicValNat 2 n.factorial) := by
  obtain ⟨A,na,ab,c⟩ := full_centralizer pg
  obtain ⟨cyc,div⟩ := CyclotomicGap.normal_abelian (by omega) G ir pr A na ab
  let f := MulAut.conjNormal (H := A)
  have le : f.ker ≤ A := by
    intro x hx
    apply c
    apply mem_centralizer_iff.mpr
    intro a ha
    have e : f x = 1 := MonoidHom.mem_ker.mp hx
    have h : x*a*x⁻¹ = a := congrArg (fun t : MulAut A => (t ⟨a,ha⟩).val) e
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have idx := (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le le)).trans (Short.aut_index A)
  rw [← A.card_mul_index]
  apply (Nat.mul_le_mul_left _ idx).trans
  obtain ⟨k,hk⟩ := (pg.to_subgroup A).exists_card_eq
  rw [hk,hn] at div
  rw [hk]
  exact degree_count pos div

end FreeJordan
end

/- MinkowskiBound — The rational Minkowski divisor. -/
section
namespace FreeJordan
open Module

theorem two_induction (n : ℕ) : TwoBound n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hn pos G fg pg
    by_cases ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤
    · by_cases im : LowRank.HasBlocks G
      · exact two_blocks ih hn G pg ir im
      exact two_primitive hn pos G pg ir im
    exact two_split ih hn G pg ir

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n : ℕ}

theorem minkowski_two (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    (Nat.card G).factorization 2 ≤ n + padicValNat 2 n.factorial := by
  let P : Sylow 2 G := Classical.arbitrary _
  let S := P.toSubgroup
  let H := S.map G.subtype
  have fs : Finite H := Finite.of_equiv S (S.equivMapOfInjective G.subtype G.subtype_injective).toEquiv
  have b := two_induction n V hn pos H fs (P.isPGroup'.map G.subtype)
  rw [show Nat.card H = Nat.card S from Subgroup.card_map_of_injective G.subtype_injective,
    show Nat.card S = 2^(Nat.card G).factorization 2 from P.card_eq_multiplicity] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

def mu (n p : ℕ) := n/(p-1) + padicValNat p (n/(p-1)).factorial

theorem minkowski (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] {p : ℕ} (hp : p.Prime) :
    (Nat.card G).factorization p ≤ mu n p := by
  by_cases e : p = 2
  · subst p
    simpa [mu] using minkowski_two hn pos G
  exact minkowski_odd hn G hp e

theorem prime_support (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (p : ℕ) (hp : p.Prime) (dv : p ∣ Nat.card G) :
    p ≤ n+1 := by
  by_contra h
  have b := minkowski hn pos G hp
  simp [mu, Nat.div_eq_of_lt (show n < p-1 by omega)] at b
  exact ((Nat.factorization_eq_zero_iff _ _).mp b).elim (fun hh => hh hp)
    (fun hh => hh.elim (fun f => f dv) (Nat.card_pos (α:=G)).ne')

theorem support_dvd (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (r : ℕ)
    (s : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ r) :
    Nat.card G ∣ ∏ p ∈ (Finset.range (r+1)).filter Nat.Prime, p ^ mu n p := by
  refine (Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α:=G)).ne').dvd.trans ?_
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ mu n p) ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
  · exact fun p hp => Nat.pow_dvd_pow p (minkowski hn pos G (Nat.prime_of_mem_primeFactors hp))
  · intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (s p pr (Nat.dvd_of_mem_primeFactors hp))),pr⟩

def minkowskiNumber (n : ℕ) := ∏ p ∈ (Finset.range (n+2)).filter Nat.Prime, p ^ mu n p

theorem order_dvd (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] : Nat.card G ∣ minkowskiNumber n :=
  support_dvd hn pos G (n+1) (prime_support hn pos G)

end FreeJordan
end

/- PrimeParts -/
section
namespace FreeJordan
open Module

def legendreSteps : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | i+1, k, p => legendreSteps i (k/p) p + k/p

theorem legendreSteps_eq {p : ℕ} (hp : p.Prime) (i k : ℕ) (lt : k < p^i) :
    legendreSteps i k p = padicValNat p k.factorial := by
  let : Fact p.Prime := ⟨hp⟩
  induction i generalizing k with
  | zero =>
    rw [pow_zero] at lt
    simp [show k = 0 by omega,legendreSteps]
  | succ i ih =>
    rw [pow_succ] at lt
    rw [legendreSteps, ih (k/p) ((Nat.div_lt_iff_lt_mul hp.pos).mpr lt),
      ← padicValNat_factorial_mul (p:=p) (k/p), padicValNat_mul_div_factorial]

end FreeJordan
end

/- SmallHOne -/
section
namespace FreeJordan
open Module LowRank SongBlocks
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n : ℕ}

theorem two_primitive_square {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {n : ℕ} (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (pr : ¬ LowRank.HasBlocks G) :
    Nat.card G ≤ 2*n*n := by
  obtain ⟨A,na,ab,c⟩ := full_centralizer pg
  obtain ⟨cyc,div⟩ := CyclotomicGap.normal_abelian (by omega) G ir pr A na ab
  let f := MulAut.conjNormal (H := A)
  have le : f.ker ≤ A := by
    intro x hx
    apply c
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have e : f x = 1 := MonoidHom.mem_ker.mp hx
    have h : x*a*x⁻¹ = a := congrArg (fun t : MulAut A => (t ⟨a,ha⟩).val) e
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have idx := (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le le)).trans (Short.aut_index A)
  rw [hn] at div
  have h := Nat.le_of_dvd pos div
  rw [← A.card_mul_index]
  apply Nat.mul_le_mul _ (idx.trans h)
  obtain ⟨k,hk⟩ := (pg.to_subgroup A).exists_card_eq
  rw [hk] at h ⊢
  cases k with
  | zero => rw [pow_zero]; omega
  | succ k =>
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 2),
      show 2-1=1 by decide,mul_one] at h
    rw [pow_succ]
    omega

end FreeJordan
end

/- SLPrimitive -/
section
namespace FreeJordan
open Module LowRank
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n : ℕ}

theorem sl_odd_or_two (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) (dim : Odd n ∨ n = 2) :
    Nat.card G < 2^(n + padicValNat 2 n.factorial) := by
  let S : Set ℕ := {m | ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ G ≤ K ∧ m = Nat.card K}
  have fs : S.Finite := by
    apply (Set.finite_Iic (minkowskiNumber n)).subset
    rintro _ ⟨K,fK,_,rfl⟩
    exact Nat.le_of_dvd (by
      unfold minkowskiNumber
      exact Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)) (order_dvd hn pos K)
  have ex : S.Nonempty := ⟨Nat.card G,G,inferInstance,le_rfl,rfl⟩
  obtain ⟨_,⟨K,fK,le,rfl⟩,maximal⟩ := fs.exists_maximal ex
  have mx (L : Subgroup (V ≃ₗ[ℚ] V)) (fl : Finite L) (ll : K ≤ L) : K = L := by
    by_contra bad
    have lt : Nat.card K < Nat.card L := by
      change Nat.card ↥(K : Set (V ≃ₗ[ℚ] V)) < Nat.card ↥(L : Set (V ≃ₗ[ℚ] V))
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      have strict : K < L := lt_of_le_of_ne ll bad
      exact Set.ncard_lt_ncard
        (show (K : Set (V ≃ₗ[ℚ] V)) ⊂ (L : Set (V ≃ₗ[ℚ] V)) from strict) (Set.toFinite _)
    exact lt.not_ge (maximal (show Nat.card L ∈ S from ⟨L,fl,le.trans ll,rfl⟩) lt.le)
  let f : K →* ℚˣ := LinearEquiv.det.comp K.subtype
  have ff : Finite f.range := (Set.finite_range f).to_subtype
  have even : 2 ∣ Nat.card f.range := by
    rcases Nat.even_or_odd (Nat.card f.range) with h|h
    · exact even_iff_two_dvd.mp h
    have hd (x) (hx : x ∈ K) : LinearEquiv.det x = 1 := by
      let z := f.rangeRestrict ⟨x,hx⟩
      have e := congrArg (fun y : f.range => y.val.val) (pow_card_eq_one' (x := z))
      apply Units.ext
      apply h.pow_injective
      simpa [z, f] using e
    rcases dim with od|two
    · exact (odd_not_maximal (hn.symm ▸ od) K hd mx).elim
    · exact (rankTwo (hn.trans two) K hd mx).elim
  have div : Nat.card G ∣ Nat.card f.ker := by
    have sub : G.subgroupOf K ≤ f.ker :=
      fun x hx => MonoidHom.mem_ker.mpr (det x.val hx)
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv]
    exact Subgroup.card_dvd_of_le sub
  obtain ⟨k,hk⟩ := pg.exists_card_eq
  have dv : 2^(k+1) ∣ Nat.card K := by
    rw [pow_succ,← hk,← f.ker.card_mul_index,Subgroup.index_ker]
    exact mul_dvd_mul div even
  rw [hk]
  apply Nat.pow_lt_pow_right (by decide)
  exact ((Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2)
    (Nat.card_pos (α := K)).ne').mp dv).trans (minkowski_two hn pos K)

end FreeJordan
end

/- SixthCircle -/
section
namespace Ternary
open Complex

noncomputable def root (m : ℕ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)

theorem prim {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (root m) m :=
  Complex.isPrimitiveRoot_exp m hm.ne'

end Ternary
end

/- VirtualCharacter -/
section
namespace Ternary
open Module
section
variable {X : Type} [Group X]

inductive Virtual : (X → ℂ) → Prop
  | ofRep {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (r : Representation ℂ X W) : Virtual r.character
  | sub {f g} : Virtual f → Virtual g → Virtual (f-g)

namespace Virtual
variable {f g : X → ℂ}

theorem lin (f : X →* ℂ) : Virtual (f : X → ℂ) := by
  let r : Representation ℂ X ℂ :=
    { toFun := fun x => f x • (1 : Module.End ℂ ℂ)
      map_one' := by rw [map_one,one_smul]
      map_mul' := by
        intro x y
        rw [map_mul,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] }
  have e : r.character = (f : X → ℂ) := by
    funext x
    change LinearMap.trace ℂ ℂ (f x • (1 : Module.End ℂ ℂ)) = f x
    simp [LinearMap.trace_one]
  exact e ▸ (ofRep r)

theorem one : Virtual (1 : X → ℂ) := lin 1

theorem zero : Virtual (0 : X → ℂ) := by
  simpa using (one (X:=X)).sub one

theorem add (hf : Virtual f) (hg : Virtual g) : Virtual (f+g) := by
  simpa using hf.sub (zero.sub hg)

theorem mul (hf : Virtual f) (hg : Virtual g) : Virtual (f*g) := by
  induction hf with
  | sub _ _ i j => rw [sub_mul]; exact i.sub j
  | ofRep r =>
    induction hg with
    | sub _ _ i j => rw [mul_sub]; exact i.sub j
    | ofRep s =>
      rw [← Representation.char_tensor]
      exact ofRep _

theorem integral [Fintype X] (hf : Virtual f) : ∃ z : ℤ, (∑ x : X, f x) = (Nat.card X : ℂ) * z := by
  have ne : (Nat.card X : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let := invertibleOfNonzero ne
  induction hf with
  | ofRep r =>
    refine ⟨(finrank ℂ r.invariants : ℤ),?_⟩
    rw [Int.cast_natCast,← Representation.card_inv_mul_sum_char_eq_finrank r,
      ← mul_assoc,mul_inv_cancel₀ ne,one_mul]
  | sub _ _ i j =>
    obtain ⟨x,hx⟩ := i
    obtain ⟨y,hy⟩ := j
    exact ⟨x-y,by simp only [Pi.sub_apply,Finset.sum_sub_distrib,hx,hy,Int.cast_sub,mul_sub]⟩

end Virtual
end
variable {V : Type} [AddCommGroup V] [Module ℂ V] (G : Subgroup (V ≃ₗ[ℂ] V))

def naturalRep : Representation ℂ G V where
  toFun g := g.val.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

variable [FiniteDimensional ℂ V]
end Ternary
end

/- Simultaneous -/
section
namespace Arc
open Module Subgroup Ternary
open Module.End Polynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G : Subgroup (V ≃ₗ[ℂ] V)}
  [Finite G]

theorem semisimple (g : G) : Module.End.IsSemisimple g.val.toLinearMap := by
  have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hpow : (g.val.toLinearMap : Module.End ℂ V) ^ (Nat.card G) = 1 := by
    ext x
    rw [Module.End.pow_apply]
    change (⇑g.val)^[Nat.card G] x = x
    rw [← LinearEquiv.pow_apply]
    change (g^(Nat.card G)).val x = x
    rw [pow_card_eq_one']
    rfl
  exact isSemisimple_of_squarefree_aeval_eq_zero
    (separable_X_pow_sub_C (1 : ℂ) hc one_ne_zero).squarefree (by simp [hpow])

theorem simultaneous [FiniteDimensional ℂ V] {d : ℕ} (dim : finrank ℂ V = d)
    {I : Type} (g : I → G) (comm : ∀ i j, g i * g j = g j * g i) :
    ∃ b : Basis (Fin d) ℂ V, ∃ a : I → Fin d → ℂ,
      ∀ i k, (g i).val (b k) = a i k • b k := by
  classical
  let f (i : I) : Module.End ℂ V := (g i).val.toLinearMap
  have pair : Pairwise fun i j => Commute (f i) (f j) := by
    intro i j _
    change f i * f j = f j * f i
    exact congrArg (fun u : G => u.val.toLinearMap) (comm i j)
  have top := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f pair (fun _ => iSup_maxGenEigenspace_eq_top _)
  let S : Set V := {x | ∀ i, ∃ a : ℂ, (g i).val x = a • x}
  have span : ⊤ ≤ Submodule.span ℂ S := by
    rw [← top]
    refine iSup_le fun a x hx => Submodule.subset_span ?_
    intro i
    refine ⟨a i,Module.End.mem_eigenspace_iff.mp ?_⟩
    have le : (⨅ j, (f j).maxGenEigenspace (a j)) ≤ (f i).maxGenEigenspace (a i) :=
      iInf_le _ i
    have hi := le hx
    rw [show f i = (g i).val.toLinearMap from rfl,
      (semisimple _).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hi
    exact hi
  obtain ⟨t,sub,eq,li⟩ := exists_linearIndependent ℂ S
  let v := Basis.mk li (by rw [Subtype.range_coe,eq];exact span)
  have : Finite t := Module.Finite.finite_basis v
  let := Fintype.ofFinite t
  have card : Fintype.card t = d := (Module.finrank_eq_card_basis v).symm.trans dim
  let e := Fintype.equivFinOfCardEq card
  let w := v.reindex e
  have mem (i : Fin d) : w i ∈ S := by
    rw [show w = v.reindex e from rfl,Basis.reindex_apply]
    simp only [v,Basis.mk_apply]
    exact sub (e.symm i).property
  choose a h using fun (i : I) (k : Fin d) => mem k i
  exact ⟨w,a,h⟩

omit [Finite G] in
theorem eigen_pow {g : G} {v : V} {a : ℂ} (eig : g.val v = a • v) (n : ℕ) :
    (g^n).val v = a^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ]
    change g.val ((g^n).val v) = _
    rw [ih,map_smul,eig,smul_smul]

omit [Finite G] in
theorem eigen_order {g : G} {v : V} {a : ℂ} (ne : v ≠ 0) (eig : g.val v = a • v) :
    a^(Nat.card G) = 1 := by
  have h := eigen_pow eig (Nat.card G)
  rw [pow_card_eq_one'] at h
  exact smul_left_injective ℂ ne (h.symm.trans (one_smul ℂ _).symm)

end Arc
end

/- TraceIdentity -/
section
namespace TraceOrbit
open Module Subgroup Ternary
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (V ≃ₗ[ℂ] V)}
variable [Fintype G]

noncomputable def tr (g : G) := LinearMap.trace ℂ V g.val.toLinearMap

end TraceOrbit
end

/- PowerIdentity -/
section
namespace TraceOrbit
open Module Subgroup Ternary Polynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (V ≃ₗ[ℂ] V)}

omit [FiniteDimensional ℂ V] in
theorem trace_eigen {ι : Type} [Fintype ι] (g : G) (b : Basis ι ℂ V)
    {a : ι → ℂ} (e : ∀ i, g.val (b i) = a i • b i) :
    tr g = ∑ i, a i := by
  classical
  rw [tr,LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.diag_apply,LinearMap.toMatrix_apply,e]

theorem trace_power [Finite G] (g : G) :
    ∃ P : ℚ[X], ∀ k : ℕ, aeval (root (Nat.card G) ^ k) P = tr (g^k) := by
  classical
  have hm : 0 < Nat.card G := Nat.card_pos
  have : NeZero (Nat.card G) := ⟨hm.ne'⟩
  obtain ⟨b,a,e⟩ := Arc.simultaneous rfl (fun _ : Unit => g) fun _ _ => rfl
  have phases (i : Fin (finrank ℂ V)) :
      ∃ t : ℕ, root (Nat.card G) ^ t = a () i := by
    obtain ⟨t,_,h⟩ := (prim hm).eq_pow_of_pow_eq_one (Arc.eigen_order (b.ne_zero i) (e () i))
    exact ⟨t,h⟩
  choose t ht using phases
  refine ⟨∑ i, Polynomial.X ^ t i,fun k => ?_⟩
  rw [map_sum,trace_eigen _ b (fun i => Arc.eigen_pow (e () i) k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow,aeval_X,← pow_mul,mul_comm,pow_mul,ht]

theorem preserve {m k : ℕ} (hm : 0 < m) (hk : m.Coprime k) (P : ℚ[X])
    (zero : aeval (root m) P = 0) : aeval (root m ^ k) P = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  have h := prim hm
  have h' := h.pow_of_coprime k hk.symm
  have eq : minpoly ℚ (root m) = minpoly ℚ (root m ^ k) := by
    rw [← h.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm),
      ← h'.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm)]
  have dvd := minpoly.dvd ℚ (root m) zero
  rw [eq] at dvd
  obtain ⟨Q,rfl⟩ := dvd
  rw [map_mul,minpoly.aeval,zero_mul]

variable [Fintype G]
end TraceOrbit
end

/- TraceInterpolation -/
section
namespace TraceGap
open Ternary
variable {X : Type} [Group X] {χ : X → ℂ}

theorem const_virtual (n : ℕ) : Virtual (fun _ : X => (n : ℂ)) := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact Virtual.zero
  | succ n ih =>
    have a := ih.add (Virtual.one (X:=X))
    simpa [Nat.cast_add,Pi.add_def,Pi.one_def] using a

noncomputable def interp (χ : X → ℂ) (s n r : ℕ) (x : X) :=
  ∏ i ∈ Finset.range r, (χ x + ((s+1+i : ℕ) : ℂ) - n)

theorem interp_virtual (h : Virtual χ) (s n r : ℕ) :
    Virtual (interp χ s n r) := by
  induction r with
  | zero =>
    unfold interp
    simp only [Finset.range_zero,Finset.prod_empty]
    exact Virtual.one
  | succ r ih =>
    have v := ih.mul ((h.add (const_virtual (s+1+r))).sub (const_virtual n))
    have e : interp χ s n (r+1) = interp χ s n r *
        (χ + (fun _ => ((s+1+r : ℕ) : ℂ)) - (fun _ => (n : ℂ))) := by
      ext x
      simp [interp,Finset.prod_range_succ]
    exact e.symm ▸ v

theorem factorial_dvd [Finite X] {n s m : ℕ} (le : s ≤ m)
    (h : Virtual χ) (id : χ 1 = n)
    (range : ∀ x : X, x ≠ 1 → ∃ a : ℕ, s < a ∧ a ≤ m ∧ χ x + a = (n : ℂ)) :
    Nat.card X * s.factorial ∣ m.factorial := by
  classical
  let := Fintype.ofFinite X
  have z (x : X) (hx : x ≠ 1) : interp χ s n (m-s) x = 0 := by
    obtain ⟨a,ha,am,e⟩ := range x hx
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (show a-(s+1) < m-s by omega))
    rw [Nat.add_sub_of_le ha,e,sub_self]
  obtain ⟨k,hk⟩ := (interp_virtual h s n (m-s)).integral
  rw [Finset.sum_eq_single 1 (fun x _ hx => z x hx) (by simp)] at hk
  have base : interp χ s n (m-s) 1 = ((s+1).ascFactorial (m-s) : ℂ) := by
    rw [interp,Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
    exact Finset.prod_congr rfl (fun i _ => by rw [id];ring)
  rw [base] at hk
  have dv : Nat.card X ∣ (s+1).ascFactorial (m-s) := by
    rw [← Int.natCast_dvd_natCast]
    refine ⟨k,?_⟩
    exact_mod_cast hk
  have r := Nat.mul_dvd_mul_left s.factorial dv
  rw [Nat.factorial_mul_ascFactorial,Nat.add_sub_of_le le,mul_comm] at r
  exact r

end TraceGap
end

/- TracePowers -/
section
namespace TraceGap
open Module Ternary TraceOrbit Polynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (V ≃ₗ[ℂ] V)} [Finite G]

theorem integral_trace (g : G) : IsIntegral ℤ (tr g) := by
  obtain ⟨b,a,e⟩ := Arc.simultaneous rfl (fun _ : Unit => g) fun _ _ => rfl
  rw [trace_eigen g b (e ())]
  apply IsIntegral.sum
  intro i _
  apply IsIntegral.of_pow (Nat.card_pos (α:=G))
  rw [Arc.eigen_order (b.ne_zero i) (e () i)]
  exact isIntegral_one

theorem same_trace {g : G} {u : ℚ} (h : tr g = (algebraMap ℚ ℂ) u)
    {k : ℕ} (hk : (Nat.card G).Coprime k) : tr (g^k) = tr g := by
  obtain ⟨P,hp⟩ := trace_power g
  have z : aeval (root (Nat.card G)) (P - C u) = 0 := by
    rw [map_sub,aeval_C,← h,sub_eq_zero]
    simpa using hp 1
  have z' := preserve Nat.card_pos hk _ z
  rwa [map_sub,hp,aeval_C,← h,sub_eq_zero] at z'

end TraceGap
end

/- TraceCutoff — A factorial form of each local bound. -/
section
namespace TraceGap
open FreeJordan

theorem factorial_step (m : ℕ) {p : ℕ} (hp : p.Prime) :
    m.factorial.factorization p = m/p + (m/p).factorial.factorization p := by
  let b := Nat.log p m + 1
  have h : Nat.log p (m / p) < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self _ _))
  have g : Nat.log p m < b + 1 := by unfold b;omega
  rw [Nat.factorization_factorial hp g,Nat.factorization_factorial hp h,
    Finset.sum_eq_sum_Ico_succ_bot (show 1 < b+1 by unfold b;omega),pow_one,
    ← Finset.sum_Ico_add (fun i => m / p ^ i) 1 b 1]
  refine congrArg (m/p + ·) (Finset.sum_congr rfl (fun i _ => ?_))
  rw [Nat.div_div_eq_div_mul,pow_add,pow_one]

theorem div_cutoff (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n + n/(p-1))/p = n/(p-1) := by
  have h := Nat.div_add_mod n (p-1)
  have l := Nat.mod_lt n (Nat.sub_pos_of_lt hp.one_lt)
  have c : n/(p-1) * p = (p-1)*(n/(p-1)) + n/(p-1) := by
    rw [← Nat.succ_mul,show (p-1).succ = p by have := hp.pos;omega,mul_comm]
  apply Nat.div_eq_of_lt_le
  · omega
  rw [Nat.succ_mul]
  omega

theorem cutoff (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n+n/(p-1)).factorial.factorization p = mu n p := by
  rw [factorial_step _ hp,div_cutoff n hp,Nat.factorization_def _ hp,mu]

end TraceGap
end

/- TraceRational -/
section
namespace TraceGap
open Module TraceOrbit
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  (G : Subgroup (V ≃ₗ[ℚ] V))

noncomputable def extend : G →* (TensorProduct ℚ ℂ V ≃ₗ[ℂ] TensorProduct ℚ ℂ V) where
  toFun g := LinearEquiv.baseChange ℚ ℂ V V g.val
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.baseChange_id
  map_mul' g h := by
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.baseChange_comp h.val.toLinearMap g.val.toLinearMap

variable [FiniteDimensional ℚ V] {G} {n s p a : ℕ}

noncomputable def trQ (g : G) := LinearMap.trace ℚ V g.val.toLinearMap

theorem trace_ext (g : G) :
    tr ((extend G).rangeRestrict g) = algebraMap ℚ ℂ (trQ g) :=
  LinearMap.trace_baseChange g.val.toLinearMap ℂ

theorem int_value [Finite G] (g : G) : ∃ z : ℤ, trQ g = (z : ℚ) := by
  have : Finite (extend G).range :=
    Finite.of_surjective _ (extend G).rangeRestrict_surjective
  have a := integral_trace ((extend G).rangeRestrict g)
  rw [trace_ext] at a
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot (FaithfulSMul.algebraMap_injective ℚ ℂ) a)
  exact ⟨z,by simpa using hz.symm⟩

end TraceGap
end

/- TraceOrder -/
section
namespace TraceGap
open Module FreeJordan
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n s p : ℕ}

def PrimeGap (G : Subgroup (V ≃ₗ[ℚ] V)) (p s : ℕ) : Prop :=
  ∀ g : G, g ≠ 1 → (∃ a : ℕ, g^(p^a) = 1) → trQ g + s < (finrank ℚ V : ℚ)

theorem assembly {N : ℕ} (pos : 0 < N) (bound : ∀ p : ℕ, p.Prime → N.factorization p ≤ mu n p) :
    N ∣ minkowskiNumber n := by
  refine (Nat.prod_primeFactors_pow_factorization pos.ne').dvd.trans ?_
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ mu n p) ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
  · exact fun p hp => Nat.pow_dvd_pow p (bound p (Nat.prime_of_mem_primeFactors hp))
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,pr⟩
  by_contra h
  have b := bound p pr
  simp [mu,Nat.div_eq_of_lt (show n < p-1 by omega)] at b
  exact ((Nat.factorization_eq_zero_iff _ _).mp b).elim (fun e => e pr)
    (fun e => e.elim (fun f => f (Nat.dvd_of_mem_primeFactors hp)) pos.ne')

end TraceGap
end

/- TraceList -/
section
namespace TraceGap
open FreeJordan

def candidates : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
   103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,
   211,223,227,229,233,239,241,251,257,263,269,271,277,281,283]

private def witness (p : ℕ) : ℕ :=
  if p%2 = 0 then 2 else if p%3 = 0 then 3 else if p%5 = 0 then 5 else
  if p%7 = 0 then 7 else if p%11 = 0 then 11 else 13

private theorem complete :
    (List.range 288).all (fun p => decide (p < 2 ∨ p ∈ candidates ∨
      (1 < witness p ∧ witness p < p ∧ p % witness p = 0))) = true := by decide +kernel

private theorem covers {p : ℕ} (hp : p.Prime) (h : p < 288) : p ∈ candidates := by
  have u := of_decide_eq_true (List.all_eq_true.mp complete p (List.mem_range.mpr h))
  rcases u with e|e|⟨a,b,c⟩
  · exact (not_lt.mpr hp.two_le e).elim
  · exact e
  rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero c) with e|e <;> omega

def quick (n p : ℕ) := p ^ (n/(p-1) + legendreSteps 9 (n/(p-1)) p)

def fast (n : ℕ) := (candidates.map (quick n)).prod

theorem fast_bound {n : ℕ} (hi : n ≤ 286) : minkowskiNumber n ≤ fast n := by
  rw [fast,← List.prod_toFinset _ (by decide +kernel : candidates.Nodup)]
  have h : (Finset.range (n+2)).filter Nat.Prime ⊆ candidates.toFinset := by
    intro p hp
    obtain ⟨h,pr⟩ := Finset.mem_filter.mp hp
    have := Finset.mem_range.mp h
    exact List.mem_toFinset.mpr (covers pr (by omega))
  unfold minkowskiNumber
  calc
    _ = ∏ p ∈ (Finset.range (n+2)).filter Nat.Prime, quick n p := by
      apply Finset.prod_congr rfl
      intro p hp
      have pr := (Finset.mem_filter.mp hp).2
      have lt := lt_of_le_of_lt (Nat.div_le_self n (p-1)) ((show n < 512 by omega).trans_le
        (show 512 ≤ p^9 from Nat.pow_le_pow_left pr.two_le 9))
      rw [quick,legendreSteps_eq pr _ _ lt,mu]
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_one_le' h
      intro p hp _
      have hp' : p ∈ candidates := List.mem_toFinset.mp hp
      have pos := List.all_eq_true.mp
        (show candidates.all (fun p => decide (1 ≤ p)) = true by decide +kernel) p hp'
      exact Nat.one_le_pow _ _ (of_decide_eq_true pos)

end TraceGap
end

/- TraceApplication -/
section
namespace TraceGap
open Module FreeJordan
open SongBlocks
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n s : ℕ}

theorem positive (n : ℕ) : 0 < minkowskiNumber n := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Finset.mem_filter.mp hp).2.pos _

end TraceGap
end

/- RationalFourBound -/
section
namespace Shortest
open Module
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {n : ℕ}

structure Shell (G : Subgroup (V ≃ₗ[ℚ] V)) (n : ℕ) where
  L : Submodule ℤ V
  stable : ∀ g : G, ∀ x ∈ L, g.val x ∈ L
  B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ
  symm : ∀ x y, B x y = B y x
  inv : ∀ g : G, ∀ x y, B (g.val x) (g.val y) = B x y
  positive : ∀ x, x ≠ 0 → 0 < B x x
  b : ℚ
  pos : 0 < b
  least : ∀ x ∈ L, x ≠ 0 → b ≤ B x x
  attained : ∃ x ∈ L, B x x = b
  col : V → (Fin n → ZMod 2)
  add : ∀ x ∈ L, ∀ y ∈ L, col (x+y) = col x + col y
  neg : ∀ x ∈ L, col (-x) = col x
  half : ∀ x ∈ L, col x = 0 → ∃ u ∈ L, x = u + u

omit [Module ℚ V] in
private theorem reduce_two (L : Submodule ℤ V) (b : Basis (Fin n) ℤ L) :
    ∃ c : V → (Fin n → ZMod 2),
    (∀ x ∈ L, ∀ y ∈ L, c (x+y) = c x + c y) ∧ (∀ x ∈ L, c (-x) = c x) ∧
    (∀ x ∈ L, c x = 0 → ∃ u ∈ L, x = u + u) := by
  classical
  let c : V → (Fin n → ZMod 2) := fun x =>
    if h : x ∈ L then fun i => (b.equivFun ⟨x,h⟩ i : ZMod 2) else 0
  have eq (x : L) (i : Fin n) : c x.val i = (b.equivFun x i : ZMod 2) := by
    simp [c,x.property]
  refine ⟨c,?_,?_,?_⟩
  · intro x hx y hy
    let X : L := ⟨x,hx⟩
    let Y : L := ⟨y,hy⟩
    funext i
    change c (X+Y).val i = c X.val i + c Y.val i
    rw [eq,eq,eq,map_add,Pi.add_apply,Int.cast_add]
  · intro x hx
    let X : L := ⟨x,hx⟩
    funext i
    change c (-X).val i = c X.val i
    rw [eq,eq,map_neg,Pi.neg_apply,Int.cast_neg]
    exact (by decide : ∀ z : ZMod 2, -z = z) _
  · intro x hx h
    let X : L := ⟨x,hx⟩
    have dvd (i : Fin n) : (2 : ℤ) ∣ b.equivFun X i := by
      have w : ((0 : ℤ) : ZMod 2) = (b.equivFun X i : ZMod 2) := by
        rw [← eq,Int.cast_zero]
        exact (congrFun h i).symm
      simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp w
    choose z hz using dvd
    let u := b.equivFun.symm z
    have hu : X = u + u := by
      apply b.equivFun.injective
      funext i
      rw [map_add,Pi.add_apply,hz,two_mul]
      rw [show b.equivFun u = z from b.equivFun.apply_symm_apply z]
    exact ⟨u.val,u.property,congrArg Subtype.val hu⟩

variable [FiniteDimensional ℚ V]

private theorem stable_lattice (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    ∃ L : Submodule ℤ V, Module.Finite ℤ L ∧ Module.Free ℤ L ∧ finrank ℤ L = n ∧
      ∀ g : G, ∀ x ∈ L, g.val x ∈ L := by
  classical
  let b := Module.finBasisOfFinrankEq ℚ V hn
  let v : G × Fin n → V := fun gi => gi.1.val (b gi.2)
  let L := Submodule.span ℤ (Set.range v)
  have stable (g : G) : L ≤ L.comap (g.val.toLinearMap.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k,i⟩,rfl⟩
    exact Submodule.subset_span (s := Set.range v) ⟨(g*k,i),rfl⟩
  have mem (i : Fin n) : b i ∈ L :=
    Submodule.subset_span ⟨(1,i),rfl⟩
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range v)
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans ℚ
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  refine ⟨L,inferInstance,inferInstance,le_antisymm ?_ ?_,fun g _ hx => stable g hx⟩
  · let c := Module.finBasis ℤ L
    have li : LinearIndependent ℚ (L.subtype ∘ c) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mp
        (c.linearIndependent.map' L.subtype L.ker_subtype)
    simpa [hn] using li.fintype_card_le_finrank
  · let w : Fin n → L := fun i => ⟨b i,mem i⟩
    have li : LinearIndependent ℤ w := LinearIndependent.of_comp L.subtype
      ((LinearIndependent.iff_fractionRing ℤ ℚ).mpr b.linearIndependent)
    simpa using li.fintype_card_le_finrank

theorem exists_shell (hn : finrank ℚ V = n) (pn : 0 < n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] : Nonempty (Shell G n) := by
  classical
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨L,fin,free,rank,stable⟩ := stable_lattice hn G
  let b := Module.finBasisOfFinrankEq ℤ L rank
  have li : LinearIndependent ℚ (L.subtype ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' L.subtype L.ker_subtype)
  have sz : Fintype.card (Fin n) = finrank ℚ V := by simp [hn]
  let B := basisOfLinearIndependentOfCardEqFinrank' _ li sz
  have same (i : Fin n) : B i = (b i).val :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ li sz) i
  have coords (i : Fin n) (x : L) :
      algebraMap ℤ ℚ (b.repr x i) = B.repr x.val i := by
    have h : (Algebra.linearMap ℤ ℚ).comp (b.coord i) =
        ((B.coord i).restrictScalars ℤ).comp L.subtype := by
      apply b.ext
      intro j
      change algebraMap ℤ ℚ (b.repr (b j) i) = B.repr (b j).val i
      rw [← same,b.repr_self_apply,B.repr_self_apply]
      split <;> simp
    exact DFunLike.congr_fun h x
  let F (g : G) (i : Fin n) : V →ₗ[ℚ] ℚ := (B.coord i).comp g.val.toLinearMap
  let A : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
    LinearMap.mk₂ ℚ (fun x y => ∑ g : G, ∑ i, F g i x * F g i y)
      (by intros; simp only [map_add,add_mul,Finset.sum_add_distrib])
      (by intros; simp only [map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc])
      (by intros; simp only [map_add,mul_add,Finset.sum_add_distrib])
      (by intros; simp only [map_smul,smul_eq_mul,Finset.mul_sum,mul_left_comm])
  have form (x y : V) : A x y = ∑ g : G, ∑ i, F g i x * F g i y := rfl
  have sy (x y : V) : A x y = A y x := by
    rw [form,form]; apply Finset.sum_congr rfl; intros
    apply Finset.sum_congr rfl; intros; exact mul_comm _ _
  have inv (k : G) (x y : V) : A (k.val x) (k.val y) = A x y := by
    rw [form,form]
    exact Fintype.sum_equiv (Equiv.mulRight k) _ _ (fun _ => rfl)
  have pos (x : V) (h : x ≠ 0) : 0 < A x x := by
    have ne : ∃ i, F 1 i x ≠ 0 := by
      by_contra! he
      apply h
      apply B.repr.injective
      ext i
      rw [map_zero,Finsupp.zero_apply]
      exact he i
    obtain ⟨i,hi⟩ := ne
    rw [form]
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    exact ⟨1,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩⟩
  have norm (x : V) (hx : x ∈ L) (ne : x ≠ 0) : ∃ k : ℕ, A x x = k := by
    let v (g : G) : L := ⟨g.val x,stable g x hx⟩
    let t : ℤ := ∑ g : G, ∑ i, b.repr (v g) i * b.repr (v g) i
    have e : A x x = (t : ℚ) := by
      rw [form]
      simp only [t,Int.cast_sum,Int.cast_mul]
      apply Finset.sum_congr rfl; intro g _
      apply Finset.sum_congr rfl; intro i _
      have hc : F g i x = (b.repr (v g) i : ℚ) := (coords i (v g)).symm
      rw [hc]
    have ht : 0 ≤ t := by
      have h := (pos x ne).le
      rw [e] at h
      exact_mod_cast h
    exact ⟨t.toNat,by rw [e,← Int.cast_natCast,Int.toNat_of_nonneg ht]⟩
  let P (k : ℕ) := ∃ x ∈ L, x ≠ 0 ∧ A x x = k
  have ex : ∃ k, P k := by
    let i : Fin n := ⟨0,pn⟩
    have h : B i ∈ L := (same i).symm ▸ (b i).property
    obtain ⟨k,hk⟩ := norm _ h (B.ne_zero i)
    exact ⟨k,_,h,B.ne_zero i,hk⟩
  obtain ⟨x,hx,nx,eq⟩ := Nat.find_spec ex
  obtain ⟨c,add,neg,half⟩ := reduce_two L b
  refine ⟨L,stable,A,sy,inv,pos,Nat.find ex,eq ▸ pos x nx,?_,⟨x,hx,eq⟩,c,add,neg,half⟩
  intro y hy ny
  obtain ⟨k,hk⟩ := norm y hy ny
  rw [hk]
  exact Nat.cast_le.mpr (Nat.find_min' ex ⟨y,hy,ny,hk⟩)

end
end Shortest
namespace Shortest.Shell
open Module
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

def S : Set V := {x | x ∈ Q.L ∧ Q.B x x = Q.b}

theorem nonempty : Q.S.Nonempty := by
  obtain ⟨x,hx,m⟩ := Q.attained
  exact ⟨x,hx,m⟩

variable {x y u : V}

theorem ne (hx : x ∈ Q.S) : x ≠ 0 := by
  intro h
  have e := hx.2
  rw [h,map_zero] at e
  exact Q.pos.ne e

theorem neg_ne (hx : x ∈ Q.S) : -x ≠ x := by
  intro e
  have z := congrArg (Q.B x) e
  rw [map_neg,hx.2] at z
  linarith [Q.pos]

theorem neg_mem (hx : x ∈ Q.S) : -x ∈ Q.S :=
  ⟨Q.L.neg_mem hx.1,by simp only [map_neg,LinearMap.neg_apply,neg_neg,hx.2]⟩

theorem act (g : G) (hx : x ∈ Q.S) : g.val x ∈ Q.S :=
  ⟨Q.stable g x hx.1,(Q.inv g x x).trans hx.2⟩

theorem doubled (hx : x ∈ Q.L) (hz : Q.col x = 0) (ne : x ≠ 0) :
    4*Q.b ≤ Q.B x x := by
  obtain ⟨w,hw,rfl⟩ := Q.half x hx hz
  have wn : w ≠ 0 := by intro e; exact ne (by rw [e,zero_add])
  simp only [map_add, LinearMap.add_apply]
  linarith [Q.least w hw wn]

theorem sum_rule (x y : V) : Q.B (x+y) (x+y) = Q.B x x + 2 * Q.B x y + Q.B y y := by
  simp only [map_add,LinearMap.add_apply,Q.symm y x]
  ring

theorem sub_rule (x y : V) : Q.B (x-y) (x-y) = Q.B x x - 2 * Q.B x y + Q.B y y := by
  simp only [map_sub,LinearMap.sub_apply,Q.symm y x]
  ring

theorem cost (hx : x ∈ Q.L) (hy : y ∈ Q.L) (hc : Q.col x = Q.col y)
    (hp : x ≠ y) (hm : x ≠ -y) : 4 * Q.b ≤ Q.B x x + Q.B y y := by
  have e : Q.col x + Q.col y = 0 := by
    rw [hc]
    funext i
    exact (by decide : ∀ z : ZMod 2, z + z = 0) _
  have a := Q.doubled (Q.L.add_mem hx hy) ((Q.add x hx y hy).trans e)
    (fun h => hm (eq_neg_of_add_eq_zero_left h))
  have h : Q.col (x-y) = 0 := by
    rw [sub_eq_add_neg,Q.add x hx _ (Q.L.neg_mem hy),Q.neg y hy,e]
  have d := Q.doubled (Q.L.sub_mem hx hy) h (sub_ne_zero.mpr hp)
  rw [Q.sum_rule] at a
  rw [Q.sub_rule] at d
  linarith

theorem same_class (hx : x ∈ Q.S) (hy : y ∈ Q.S) (hc : Q.col x = Q.col y) :
    x = y ∨ x = -y := by
  by_contra! h
  have e := Q.cost hx.1 hy.1 hc h.1 h.2
  linarith [hx.2,hy.2,Q.pos]

def colors (s : Set V) := Q.col '' s

theorem count {s : Set V} (sub : s ⊆ Q.S) (sgn : ∀ x ∈ s, -x ∈ s) :
    s.Finite ∧ s.ncard = 2 * (Q.colors s).ncard := by
  classical
  have lift (a : Q.colors s) : ∃ x ∈ s, Q.col x = a.val := a.property
  choose v hv eq using lift
  let f : Bool × Q.colors s → s :=
    fun a => if a.1 then ⟨-(v a.2),sgn _ (hv _)⟩ else ⟨v a.2,hv _⟩
  have val (i : Bool) (a : Q.colors s) : Q.col (f (i,a)).val = a.val := by
    cases i
    · exact eq a
    exact (Q.neg _ (sub (hv a)).1).trans (eq a)
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have e : a = b := Subtype.ext (by rw [← val i a,← val j b,h])
    subst b
    have ne := Q.neg_ne (sub (hv a))
    have k := congrArg Subtype.val h
    cases i <;> cases j
    · rfl
    · exact (ne k.symm).elim
    · exact (ne k).elim
    · rfl
  have sur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    let a : Q.colors s := ⟨_,x,hx,rfl⟩
    rcases Q.same_class (sub hx) (sub (hv a)) (eq a).symm with h|h
    · exact ⟨(false,a),Subtype.ext h.symm⟩
    · exact ⟨(true,a),Subtype.ext h.symm⟩
  have : Finite s := Finite.of_surjective f sur
  refine ⟨Set.finite_coe_iff.mp this,?_⟩
  rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),
    Nat.card_prod,Nat.card_coe_set_eq]
  simp

theorem finite : Q.S.Finite := (Q.count (Set.Subset.refl _) (fun _ => Q.neg_mem)).1

end
end Shortest.Shell
namespace Shortest
open Module Subgroup FreeJordan SongBlocks
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {X : Type} [Group X] [Finite X]

theorem fixed_complement (ρ : X →* V ≃ₗ[ℚ] V) (faith : Function.Injective ρ)
    (det : ∀ g, LinearEquiv.det (ρ g) = 1) (P : Submodule ℚ V)
    (fix : ∀ g, ∀ x ∈ P, ρ g x = x) :
    ∃ Q : Submodule ℚ V, finrank ℚ P + finrank ℚ Q = finrank ℚ V ∧
      ∃ A : Subgroup (Q ≃ₗ[ℚ] Q), Finite A ∧ (∀ a ∈ A, LinearEquiv.det a = 1) ∧
        Nat.card X = Nat.card A := by
  let G := ρ.range
  have : Finite G := (Set.finite_range ρ).to_subtype
  have fx : ∀ g ∈ G, ∀ x ∈ P, g x = x := by
    rintro _ ⟨k,rfl⟩ x hx
    exact fix k x hx
  have hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P := fun g hg x hx => (fx g hg x hx).symm ▸ hx
  obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
  obtain ⟨f,hf⟩ := restrict_group G Q hQ
  let e := P.prodEquivOfIsCompl Q hq
  have eq (x : G) :
      e.symm.trans (((1 : P ≃ₗ[ℚ] P).prodCongr (f x)).trans e) = x.val := by
    ext y
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective y
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply]
    change u.val + (f x v : V) = x.val (u.val+v.val)
    rw [hf,map_add,fx x.val x.property _ u.property]
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (by rw [← eq x,h,eq y])
  refine ⟨Q,Submodule.finrank_add_eq_of_isCompl hq,f.range,(Set.finite_range f).to_subtype,
    ?_,?_⟩
  · rintro _ ⟨g,rfl⟩
    rw [← block_det_right e,eq]
    obtain ⟨k,hk⟩ := g.property
    rw [← hk]
    exact det k
  · have hc : Nat.card f.range = Nat.card G := Nat.card_range_of_injective inj
    exact (Nat.card_range_of_injective faith).symm.trans hc.symm

theorem one_dim (G : Subgroup (V ≃ₗ[ℚ] V)) (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hn : finrank ℚ V ≤ 1) : Nat.card G = 1 := by
  have triv (g : G) : g = 1 := by
    apply Subtype.ext
    ext x
    change g.val x = x
    by_cases nx : x = 0
    · rw [nx,map_zero]
    have sp : ℚ ∙ x = ⊤ := by
      apply Submodule.eq_of_le_of_finrank_le le_top
      rw [finrank_span_singleton nx,finrank_top]
      exact hn
    have d : finrank ℚ V = 1 := by
      rw [← finrank_span_singleton (K:=ℚ) nx,sp,finrank_top]
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (show g.val x ∈ ℚ ∙ x by rw [sp];exact Submodule.mem_top)
    have act : g.val.toLinearMap = r • LinearMap.id := by
      apply LinearMap.ext_on sp
      rintro _ (rfl : _ = x)
      exact hr.symm
    have hdet : LinearMap.det g.val.toLinearMap = 1 := by
      rw [← LinearEquiv.coe_det,det _ g.property]
      rfl
    rw [act,LinearMap.det_smul,LinearMap.det_id,d,pow_one,mul_one] at hdet
    rw [← hr,hdet,one_smul]
  have : Subsingleton G := ⟨fun g k => (triv g).trans (triv k).symm⟩
  exact Nat.card_unique

theorem fixed_hyperplane (ρ : X →* V ≃ₗ[ℚ] V) (faith : Function.Injective ρ)
    (det : ∀ g, LinearEquiv.det (ρ g) = 1) (P : Submodule ℚ V)
    (fix : ∀ g, ∀ x ∈ P, ρ g x = x) (d : finrank ℚ V ≤ finrank ℚ P + 1) :
    Nat.card X = 1 := by
  obtain ⟨Q,e,A,f,da,c⟩ := fixed_complement ρ faith det P fix
  exact c.trans (one_dim A da (by omega))

end Shortest
namespace Shortest
open Module Subgroup FreeJordan SongBlocks
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {X : Type} [Group X] [Finite X]

theorem fixed_point (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) (x : V) (ne : x ≠ 0) :
    ∃ Q : Submodule ℚ V, 1 + finrank ℚ Q = finrank ℚ V ∧
      ∃ A : Subgroup (Q ≃ₗ[ℚ] Q), Finite A ∧ (∀ a ∈ A, LinearEquiv.det a = 1) ∧
        Nat.card (MulAction.stabilizer G x) = Nat.card A := by
  let H := MulAction.stabilizer G x
  have f (g : H) (y : V) (hy : y ∈ ℚ ∙ x) :
      (G.subtype.comp H.subtype) g y = y := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul]
    exact congrArg (a • ·) (show g.val.val x = x from g.property)
  have k := fixed_complement (G.subtype.comp H.subtype) (G.subtype_injective.comp H.subtype_injective)
    (fun g => det _ g.val.property) _ f
  rwa [finrank_span_singleton ne] at k

end Shortest
namespace Shortest
open Module
open scoped Pointwise
variable {V : Type} [AddCommGroup V] [Module ℚ V] {s : Set V}

def symmetries (s : Set V) : Subgroup (V ≃ₗ[ℚ] V) :=
  MulAction.stabilizer (V ≃ₗ[ℚ] V) s

theorem symmetry_iff {g : V ≃ₗ[ℚ] V} : g ∈ symmetries s ↔ ∀ y, g y ∈ s ↔ y ∈ s :=
  MulAction.mem_stabilizer_set

theorem symmetry {g : V ≃ₗ[ℚ] V} (fin : s.Finite) (sub : ∀ y ∈ s, g y ∈ s) :
    g ∈ symmetries s := by
  have maps : Set.MapsTo g s s := fun _ hy => sub _ hy
  have bij := (fin.injOn_iff_bijOn_of_mapsTo maps).mp g.injective.injOn
  apply symmetry_iff.mpr
  intro y
  refine ⟨fun h => ?_,sub y⟩
  obtain ⟨z,hz,e⟩ := bij.surjOn h
  exact g.injective e ▸ hz

theorem finite_symmetries (fin : s.Finite) (sp : Submodule.span ℚ s = ⊤) :
    Finite (symmetries s) := by
  have : Finite s := fin.to_subtype
  let f : symmetries s → s → s := fun g x =>
    ⟨g.val x.val,(symmetry_iff.mp g.property x.val).mpr x.property⟩
  refine Finite.of_injective f ?_
  intro g h eq
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on sp
  intro x hx
  exact congrArg Subtype.val (congrFun eq ⟨x,hx⟩)

theorem span_stable (G : Subgroup (V ≃ₗ[ℚ] V)) (h : G ≤ symmetries s) :
    ∀ g ∈ G, ∀ x ∈ Submodule.span ℚ s, g x ∈ Submodule.span ℚ s := by
  intro g hg
  let P := Submodule.span ℚ s
  have a : P ≤ P.comap g.toLinearMap := by
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span ((symmetry_iff.mp (h hg) x).mpr hx)
  exact fun _ hx => a hx

theorem full_symmetries (G : Subgroup (V ≃ₗ[ℚ] V))
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (fin : s.Finite) (nz : ∃ x ∈ s, x ≠ 0) (sub : ∀ g : G, ∀ x ∈ s, g.val x ∈ s) :
    G = symmetries s := by
  have le : G ≤ symmetries s := fun g hg => symmetry fin (sub ⟨g,hg⟩)
  refine mx _ ?_ le
  apply finite_symmetries fin
  rcases ir _ (span_stable G le) with h|h
  · obtain ⟨x,hx,ne⟩ := nz
    have hx' : x ∈ Submodule.span ℚ s := Submodule.subset_span hx
    rw [h,Submodule.mem_bot] at hx'
    exact (ne hx').elim
  exact h

end Shortest
namespace Shortest
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {x y : V}

theorem no_reflection (det : ∀ g ∈ G, LinearEquiv.det g = 1) (ne : -x ≠ x)
    {f : Module.Dual ℚ V} (hf : f x = 2) : Module.reflection hf ∉ G := by
  intro h
  let P := LinearMap.ker f
  let H := fixingSubgroup G (P : Set V)
  have bound : finrank ℚ V ≤ finrank ℚ P + 1 := by
    have l := f.range.finrank_le
    rw [Module.finrank_self] at l
    have e : finrank ℚ f.range + finrank ℚ P = finrank ℚ V :=
      f.finrank_range_add_finrank_ker
    omega
  have one : Nat.card H = 1 := fixed_hyperplane (G.subtype.comp H.subtype)
    (G.subtype_injective.comp H.subtype_injective) (fun g => det _ g.val.property)
    P (fun g => (mem_fixingSubgroup_iff G).mp g.property) bound
  let g : G := ⟨_,h⟩
  have m : g ∈ H := by
    apply (mem_fixingSubgroup_iff G).mpr
    intro z hz
    change Module.reflection hf z = z
    rw [Module.reflection_apply,show f z = 0 from hz,zero_smul,sub_zero]
  have sub := (Nat.card_eq_one_iff_unique.mp one).1
  have e : Module.reflection hf x = x :=
    congrArg (fun k : H => k.val.val x) (sub.allEq ⟨g,m⟩ 1)
  exact ne ((Module.reflection_apply_self hf).symm.trans e)

end Shortest
end

/- ThirdPlane -/
section
namespace Shortest.Shell
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

theorem plane_minimum (U : Submodule ℚ V)
    (ne : ∃ v ∈ U, v ∈ Q.L ∧ v ≠ 0) :
    ∃ v ∈ U, v ∈ Q.L ∧ v ≠ 0 ∧
      ∀ w ∈ U, w ∈ Q.L → 4 * Q.B w w ≤ 3 * Q.B v v → w = 0 := by
  classical
  let cost (x : V) : ℕ := ⌊4 * Q.B x x / Q.b⌋₊
  let P (m : ℕ) := ∃ x ∈ U, x ∈ Q.L ∧ x ≠ 0 ∧ cost x = m
  have ex : ∃ m, P m := by
    obtain ⟨x,hx,hx',nx⟩ := ne
    exact ⟨_,x,hx,hx',nx,rfl⟩
  obtain ⟨x,hx,hx',nx,e⟩ := Nat.find_spec ex
  refine ⟨x,hx,hx',nx,?_⟩
  intro w hw hw' le
  by_contra nw
  have lb := Q.least _ hx' nx
  have lt : 4 * Q.B w w / Q.b + 1 ≤ 4 * Q.B x x / Q.b := by
    rw [← div_self Q.pos.ne',← add_div]
    exact (div_le_div_iff_of_pos_right Q.pos).mpr (by linarith)
  have ord : cost x ≤ cost w := e.trans_le (Nat.find_min' ex ⟨w,hw,hw',nw,rfl⟩)
  have low : (cost x : ℚ) ≤ 4 * Q.B w w / Q.b :=
    (Nat.cast_le.mpr ord).trans (Nat.floor_le (div_nonneg
      (mul_nonneg (by norm_num) (Q.positive _ nw).le) Q.pos.le))
  have hi : 4 * Q.B x x / Q.b < (cost x : ℚ) + 1 := Nat.lt_floor_add_one _
  linarith

theorem reduced_pair {U : Submodule ℚ V} {x y : V}
    (lx : x ∈ Q.L) (ly : y ∈ Q.L)
    (sh : ∀ w ∈ U, w ∈ Q.L → 4 * Q.B w w ≤ 3 * Q.B x x → w = 0)
    (span : U = Submodule.span ℚ ({x,y} : Set V))
    (sy : Q.B y y = Q.B x x) (ang : 2 * Q.B x y = - Q.B x x)
    {z : V} (hz : z ∈ U) (lz : z ∈ Q.L) :
    ∃ a b : ℤ, (a : ℚ) • x + (b : ℚ) • y = z := by
  rw [span] at hz
  obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp hz
  let c := a - (round a : ℚ)
  let d := b - (round b : ℚ)
  let w := c • x + d • y
  have hw : w ∈ U := by
    rw [span]
    exact Submodule.mem_span_pair.mpr ⟨c,d,rfl⟩
  have eq : w = z - ((round a : ℚ) • x + (round b : ℚ) • y) := by
    rw [← e]
    dsimp [w,c,d]
    module
  have lw : w ∈ Q.L := by
    rw [eq,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact Q.L.sub_mem lz (Q.L.add_mem (Q.L.smul_mem _ lx) (Q.L.smul_mem _ ly))
  have neg : 0 ≤ Q.B x x := by
    by_cases h : x = 0
    · simp [h]
    exact (Q.positive _ h).le
  have small : 4 * Q.B w w ≤ 3 * Q.B x x := by
    have h : 4 * (c*c - c*d + d*d) ≤ 3 := by
      have ac : |c| ≤ 1/2 := abs_sub_round a
      have ad : |d| ≤ 1/2 := abs_sub_round b
      obtain ⟨cl,cu⟩ := abs_le.mp ac
      obtain ⟨dl,du⟩ := abs_le.mp ad
      nlinarith [mul_nonneg (sub_nonneg.mpr cu) (sub_nonneg.mpr cl),
        mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr dl),
        mul_nonneg (sub_nonneg.mpr cu) (sub_nonneg.mpr du),
        mul_nonneg (sub_nonneg.mpr cl) (sub_nonneg.mpr dl)]
    have cross : Q.B x y = -(Q.B x x)/2 := by linarith
    dsimp only [w]
    rw [Q.sum_rule]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sy,cross]
    linarith only [mul_le_mul_of_nonneg_right h neg]
  have zero := sh w hw lw small
  rw [eq] at zero
  exact ⟨_,_,(sub_eq_zero.mp zero).symm⟩

end Shortest.Shell
namespace Shortest
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ}

def moved (g : V ≃ₗ[ℚ] V) := LinearMap.range (LinearMap.id - g.toLinearMap)

theorem moved_mem (g : V ≃ₗ[ℚ] V) (x : V) : x - g x ∈ moved g :=
  ⟨x,rfl⟩

theorem moved_stable {g : V ≃ₗ[ℚ] V} {x : V} (h : x ∈ moved g) : g x ∈ moved g := by
  obtain ⟨y,rfl⟩ := h
  change g (y - g y) ∈ _
  rw [map_sub]
  exact moved_mem _ _

theorem moved_eq {g : V ≃ₗ[ℚ] V} (pow : g^3 = 1)
    {x : V} (h : x ∈ moved g) : x + g x + g (g x) = 0 := by
  obtain ⟨y,rfl⟩ := h
  have e : g (g (g y)) = y := congrArg (fun f : V ≃ₗ[ℚ] V => f y) pow
  change y - g y + g (y - g y) + g (g (y - g y)) = 0
  rw [map_sub,map_sub,e]
  abel

namespace Shell
variable (Q : Shell G n)

theorem third_geometry {g : G} (pow : g.val^3 = 1)
    {x : V} (hx : x ∈ moved g.val) :
    2 * Q.B x (g.val x) = -Q.B x x ∧
    ∀ w, Q.B (x - g.val x) (w - g.val w) = 3 * Q.B x w := by
  have e := moved_eq pow hx
  have rel (v : V) : Q.B x v + Q.B (g.val x) v + Q.B (g.val (g.val x)) v = 0 := by
    have h : Q.B (x + g.val x + g.val (g.val x)) v = 0 := by rw [e,map_zero]; rfl
    simpa only [map_add,LinearMap.add_apply] using h
  have eq (w : V) := rel (g.val w)
  simp only [Q.inv g] at eq
  constructor
  · have h := eq x
    rw [Q.symm (g.val x)] at h
    linarith
  intro w
  simp only [map_sub,LinearMap.sub_apply,Q.inv g]
  linarith [eq w]

variable [FiniteDimensional ℚ V]

theorem third_span {g : G} {x : V} (hx : x ∈ moved g.val) (nx : x ≠ 0)
    (ang : 2 * Q.B x (g.val x) = - Q.B x x)
    (dim : finrank ℚ (moved g.val) ≤ 2) :
    moved g.val = Submodule.span ℚ ({x,g.val x} : Set V) := by
  have off : g.val x ∉ ℚ ∙ x := by
    intro bad
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp bad
    have pos := Q.positive x nx
    rw [← ha,map_smul,smul_eq_mul] at ang
    have half : a = -1/2 := mul_right_cancel₀ pos.ne' (by linarith)
    have sy := Q.inv g x x
    rw [← ha,half] at sy
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at sy
    linarith
  have le : Submodule.span ℚ ({x,g.val x} : Set V) ≤ moved g.val := by
    apply Submodule.span_le.mpr
    rintro y (rfl|h)
    · exact hx
    rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ moved_stable hx
  have lt : ℚ ∙ x < Submodule.span ℚ ({x,g.val x} : Set V) := by
    constructor
    · apply Submodule.span_mono
      exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    intro l
    exact off (l (Submodule.subset_span (by simp)))
  have d := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton nx] at d
  exact (Submodule.eq_of_le_of_finrank_le le (by omega)).symm

theorem third_integral {g : G} (pow : g.val^3 = 1)
    (dim : finrank ℚ (moved g.val) ≤ 2)
    (ne : ∃ v ∈ moved g.val, v ∈ Q.L ∧ v ≠ 0) :
    ∃ x ∈ Q.L, x ≠ 0 ∧ ∀ w ∈ Q.L, ∃ m : ℤ, 2 * Q.B x w = m * Q.B x x := by
  obtain ⟨x,hx,lx,nx,sh⟩ := Q.plane_minimum _ ne
  obtain ⟨ang,pair⟩ := Q.third_geometry pow hx
  have span := Q.third_span hx nx ang dim
  refine ⟨x,lx,nx,?_⟩
  intro w hw
  have l := Q.L.sub_mem hw (Q.stable g _ hw)
  obtain ⟨a,b,e⟩ := Q.reduced_pair lx (Q.stable g _ lx) sh span (Q.inv g x x) ang
    (moved_mem _ w) l
  refine ⟨a-b,?_⟩
  have h := pair w
  rw [← e] at h
  simp only [map_sub,LinearMap.sub_apply,map_add,map_smul,smul_eq_mul,
    Q.inv g,Q.symm (g.val x) x] at h
  rw [Int.cast_sub]
  linarith only [h,congrArg ((a : ℚ) * ·) ang,congrArg ((b : ℚ) * ·) ang]

end Shell
end Shortest
namespace Shortest
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

theorem Shell.no_root (Q : Shell G n) (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (eq : G = symmetries Q.S) {x : V} (lx : x ∈ Q.L) (nx : x ≠ 0)
    (root : ∀ w ∈ Q.L, ∃ m : ℤ, 2 * Q.B x w = m * Q.B x x) : False := by
  let f : Module.Dual ℚ V := (2 / Q.B x x) • Q.B x
  have pos := (Q.positive _ nx).ne'
  have val (y : V) : f y = 2 * Q.B x y / Q.B x x := by
    simp only [f,LinearMap.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  have hf : f x = 2 := by rw [val,mul_div_cancel_right₀ _ pos]
  have ne : -x ≠ x := by
    intro h
    have t := congrArg (Q.B x) h
    rw [map_neg] at t
    exact pos (neg_eq_self.mp t)
  apply no_reflection det ne hf
  rw [eq]
  apply symmetry Q.finite
  intro y hy
  obtain ⟨m,hm⟩ := root y hy.1
  rw [Module.reflection_apply,val,hm,mul_div_cancel_right₀ _ pos]
  constructor
  · rw [Int.cast_smul_eq_zsmul]
    exact Q.L.sub_mem hy.1 (Q.L.smul_mem _ lx)
  rw [Q.sub_rule,hy.2,Q.symm y ((m : ℚ) • x)]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  linarith only [congrArg ((m : ℚ) * ·) hm]

theorem no_third_plane (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (g : G) (p : g^3 = 1) (ng : g ≠ 1) : 2 < finrank ℚ (moved g.val) := by
  have : Nontrivial V := by
    by_contra! h
    exact ng (Subtype.ext (LinearEquiv.ext fun x => Subsingleton.elim _ _))
  obtain ⟨Q⟩ := exists_shell rfl (finrank_pos_iff.mpr this) G
  obtain ⟨v,hv⟩ := Q.nonempty
  have eq := full_symmetries G mx ir Q.finite ⟨v,hv,Q.ne hv⟩ (fun h _ => Q.act h)
  have top : Submodule.span ℚ Q.S = ⊤ := by
    rcases ir _ (span_stable G eq.le) with b|t
    · have h : v ∈ Submodule.span ℚ Q.S := Submodule.subset_span hv
      rw [b,Submodule.mem_bot] at h
      exact (Q.ne hv h).elim
    exact t
  have mov : ∃ y ∈ Q.S, y ≠ g.val y := by
    by_contra! bad
    apply ng
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.ext_on top (fun x h => (bad x h).symm)
  obtain ⟨y,hy,ny⟩ := mov
  have e : g.val^3 = 1 := congrArg G.subtype p
  by_contra! dim
  obtain ⟨x,lx,nx,hx⟩ := Q.third_integral e dim
    ⟨_,moved_mem _ y,Q.L.sub_mem hy.1 (Q.stable g y hy.1),sub_ne_zero.mpr ny⟩
  exact Q.no_root det eq lx nx hx

end Shortest
end

/- ModTwo -/
section
namespace BinaryPlane
open Module Subgroup Shortest
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {n : ℕ} {G : Subgroup (V ≃ₗ[ℚ] V)}

def fixed {K W : Type} [Field K] [AddCommGroup W] [Module K W] (g : W ≃ₗ[K] W) :=
  LinearMap.ker (LinearMap.id - g.toLinearMap)

theorem fixed_iff {K W : Type} [Field K] [AddCommGroup W] [Module K W] {g : W ≃ₗ[K] W}
    {x : W} : x ∈ fixed g ↔ g x = x := by
  change x - g x = 0 ↔ _
  rw [sub_eq_zero,eq_comm]

end BinaryPlane
end

/- CyclotomicPID -/
section
namespace ShortCyclo
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal
open Real Module

noncomputable def bound (K : Type) [Field K] [NumberField K] : ℕ :=
  ⌊(4 / π)^InfinitePlace.nrComplexPlaces K *
    (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K : ℝ)^(finrank ℚ K) * √|↑(discr K)|)⌋₊

variable (K : Type) [Field K] [NumberField K]

theorem bound_seven [IsCyclotomicExtension {7} ℚ K] : bound K ≤ 4 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  apply Nat.le_of_lt_succ
  change bound K < 5
  unfold bound
  rw [Nat.floor_lt (by positivity),discr_prime 7 K,IsCyclotomicExtension.finrank (n:=7) K
    (Polynomial.cyclotomic.irreducible_rat (by decide)),nrComplexPlaces_eq_totient_div_two 7,
    Nat.totient_prime Nat.prime_seven]
  norm_num [Nat.factorial]
  have hs : √(16807 : ℝ) ≤ 130 := by rw [Real.sqrt_le_iff];norm_num
  calc
    _ ≤ (4/(3:ℝ))^3 * (5 / 324 * 130) := by gcongr; exact pi_gt_three.le
    _ < 5 := by norm_num

theorem bound_eleven [IsCyclotomicExtension {11} ℚ K] : bound K ≤ 59 := by
  have : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  apply Nat.le_of_lt_succ
  change bound K < 60
  unfold bound
  rw [Nat.floor_lt (by positivity),discr_prime 11 K,IsCyclotomicExtension.finrank (n:=11) K
    (Polynomial.cyclotomic.irreducible_rat (by decide)),nrComplexPlaces_eq_totient_div_two 11,
    Nat.totient_prime Nat.prime_eleven]
  norm_num [Nat.factorial]
  have hs : √(2357947691 : ℝ) ≤ 48600 := by rw [Real.sqrt_le_iff];norm_num
  calc
    _ ≤ (4/(3.14:ℝ))^5 * (567 / 1562500 * 48600) := by
      gcongr; exact pi_gt_d2.le
    _ < 60 := by norm_num

theorem norm_residue {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ K] (P : Ideal (𝓞 K))
    [P.IsPrime] [P.LiesOver (span {(q:ℤ)})] (ne : q ≠ p) :
    1 < q^(P.inertiaDeg ℤ) ∧ q^(P.inertiaDeg ℤ) % p = 1 := by
  have qp : Nat.Prime q := Fact.out
  have pp : Nat.Prime p := Fact.out
  have nd : ¬ q ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq qp pp).mp h)
  rw [inertiaDeg_eq_of_not_dvd q K P nd]
  have nz : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ne ((Nat.prime_dvd_prime_iff_eq pp qp).mp h).symm
  have e := congrArg ZMod.val (pow_orderOf_eq_one (q : ZMod p))
  rw [← Nat.cast_pow,ZMod.val_natCast,ZMod.val_one] at e
  have pos : 0 < orderOf (q : ZMod p) := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1, Nat.sub_pos_of_lt pp.one_lt, ZMod.pow_card_sub_one_eq_one nz⟩)
  exact ⟨Nat.one_lt_pow pos.ne' qp.one_lt,e⟩

end ShortCyclo
namespace ShortCyclo
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal
variable {R : Type} [CommRing R]

theorem poly23 {z : R} (h : ∑ k ∈ Finset.range 11, z^k = 0) :
    (1+z+z^3) ∣ z-4 ∧ (1+z+z^3) ∣ 23 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  constructor
  · refine ⟨1+3*z+3*z^2+2*z^3+z^4+2*z^5+2*z^6+3*z^7+z^8+3*z^9,?_⟩
    linear_combination (-5+2*z-3*z^2) * h
  refine ⟨-2-14*z-17*z^2-12*z^3-5*z^4-9*z^5-10*z^6-16*z^7-6*z^8-15*z^9,?_⟩
  linear_combination (25-9*z+15*z^2) * h

theorem residue_integer (J : Ideal R) (z : R)
    (gen : Algebra.adjoin ℤ ({z} : Set R) = ⊤) (val : z - 4 ∈ J)
    (x : R) : ∃ a : ℤ, Ideal.Quotient.mk J x = ↑a := by
  have hx : x ∈ Algebra.adjoin ℤ ({z} : Set R) := by rw [gen];trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = z := hy
    refine ⟨4,?_⟩
    have e := Ideal.Quotient.eq_zero_iff_mem.mpr val
    rw [map_sub,sub_eq_zero] at e
    rw [map_ofNat] at e
    simpa using e
  | algebraMap a =>
    exact ⟨a,by simp⟩
  | add y w _ _ iy iw =>
    obtain ⟨a,ha⟩ := iy
    obtain ⟨b,hb⟩ := iw
    exact ⟨a+b,by rw [map_add,ha,hb,Int.cast_add]⟩
  | mul y w _ _ iy iw =>
    obtain ⟨a,ha⟩ := iy
    obtain ⟨b,hb⟩ := iw
    exact ⟨a*b,by rw [map_mul,ha,hb,Int.cast_mul]⟩

theorem ideal23 (P : Ideal R) (char : ∀ a : ℤ, (a:R) ∈ P ↔ (23:ℤ) ∣ a)
    (z : R) (gen : Algebra.adjoin ℤ ({z} : Set R) = ⊤)
    (hz : ∑ k ∈ Finset.range 11, z^k = 0) (rh : Ideal.Quotient.mk P z = 4) :
    Submodule.IsPrincipal P := by
  let J := Ideal.span ({1 + z + z^3} : Set R)
  obtain ⟨d,t⟩ := poly23 hz
  have mem : (23:R) ∈ P := by simpa using (char 23).mpr (dvd_refl _)
  have le : J ≤ P := by
    apply (Ideal.span_singleton_le_iff_mem P).mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have m := Ideal.Quotient.eq_zero_iff_mem.mpr mem
    rw [map_add,map_add,map_pow,rh,map_one]
    rw [map_ofNat] at m
    linear_combination 3 * m
  have rev : P ≤ J := by
    intro x hx
    obtain ⟨a,ha⟩ := residue_integer J z gen (Ideal.mem_span_singleton.mpr d) x
    have dj : x - (a:R) ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,ha,map_intCast,sub_self]
    have hp : (a:R) ∈ P := by
      have f := P.sub_mem hx (le dj)
      rwa [sub_sub_cancel] at f
    have aj : (a:R) ∈ J := by
      apply Ideal.mem_span_singleton.mpr
      apply t.trans
      obtain ⟨b,e⟩ := (char a).mp hp
      exact ⟨b,by rw [e,Int.cast_mul,Int.cast_ofNat]⟩
    have h := J.add_mem dj aj
    rwa [sub_add_cancel] at h
  rw [le_antisymm rev le]
  exact ⟨1+z+z^3,rfl⟩

end ShortCyclo
namespace ShortCyclo
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {11} ℚ K]

theorem choose_generator (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (span {(23:ℤ)})] :
    Submodule.IsPrincipal P := by
  have char (a : ℤ) : (a : 𝓞 K) ∈ P ↔ (23:ℤ) ∣ a := by
    simpa [Ideal.mem_span_singleton] using
      (Ideal.mem_of_liesOver P (span {(23:ℤ)}) a).symm
  let f := Ideal.Quotient.mk P
  have char' (a : ℤ) : (a : (𝓞 K) ⧸ P) = 0 ↔ (23:ℤ) ∣ a := by
    rw [← map_intCast f,← char]
    exact Ideal.Quotient.eq_zero_iff_mem
  have c23 : (23 : (𝓞 K) ⧸ P) = 0 := by simpa using (char' 23).mpr (dvd_refl _)
  have c11 : (11 : (𝓞 K) ⧸ P) ≠ 0 := by simpa using (char' 11).not.mpr (by decide)
  have c3 : (3 : (𝓞 K) ⧸ P) ≠ 0 := by simpa using (char' 3).not.mpr (by decide)
  have h := zeta_spec 11 ℚ K
  let u := h.toInteger
  have hu : IsPrimitiveRoot u 11 := h.toInteger_isPrimitiveRoot
  have ne : f u ≠ 1 := by
    intro e
    have z := congrArg f (hu.geom_sum_eq_zero (by decide))
    simp only [map_sum,map_pow,e,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_one,map_zero] at z
    exact c11 z
  have pr : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  have ord : orderOf (f u) = 11 := orderOf_eq_prime (by rw [← map_pow,hu.pow_eq_one,map_one]) ne
  have hr : IsPrimitiveRoot (f u) 11 := ord ▸ IsPrimitiveRoot.orderOf (f u)
  have pw : (4 : (𝓞 K) ⧸ P)^11 = 1 := by linear_combination 182361 * c23
  obtain ⟨i,lt,e⟩ := hr.eq_pow_of_pow_eq_one pw
  have ni : i ≠ 0 := by
    intro z
    rw [z,pow_zero] at e
    apply c3
    linear_combination -e
  have h' := h.pow_of_coprime i (Nat.coprime_of_lt_prime ni lt Nat.prime_eleven).symm
  apply ideal23 P char h'.toInteger (adjoin_singleton_eq_top h')
    (h'.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide))
  have hu' : h'.toInteger = u ^ i := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [map_pow]
    exact (h'.coe_toInteger).trans (congrArg (· ^ i) h.coe_toInteger.symm)
  rw [hu',map_pow]
  exact e

end ShortCyclo
namespace ShortCyclo
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal

theorem residue23 {q k : ℕ} (prime : q.Prime)
    (gt : 1 < q^k) (le : q^k ≤ 59) (val : q^k % 11 = 1) :
    q = 23 := by
  have reject (a b : ℕ) (pa : a.Prime) (pb : b.Prime)
      (ha : a ∣ q^k) (hb : b ∣ q^k) (ne : a ≠ b) : False := by
    have ea := (Nat.prime_dvd_prime_iff_eq pa prime).mp (pa.dvd_of_dvd_pow ha)
    have eb := (Nat.prime_dvd_prime_iff_eq pb prime).mp (pb.dvd_of_dvd_pow hb)
    exact ne (ea.trans eb.symm)
  have cases : q^k = 12 ∨ q^k = 23 ∨ q^k = 34 ∨ q^k = 45 ∨ q^k = 56 := by omega
  rcases cases with e|e|e|e|e
  · exact (reject 2 3 (by decide) (by decide) (by rw [e];decide)
      (by rw [e];decide) (by decide)).elim
  · have ne : k ≠ 0 := by intro z;rw [z,pow_zero] at gt;omega
    exact (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 23)).mp
      (by rw [← e]; exact dvd_pow_self q ne)
  · exact (reject 2 17 (by decide) (by decide) (by rw [e];decide)
      (by rw [e];decide) (by decide)).elim
  · exact (reject 3 5 (by decide) (by decide) (by rw [e];decide)
      (by rw [e];decide) (by decide)).elim
  exact (reject 2 7 (by decide) (by decide) (by rw [e];decide)
    (by rw [e];decide) (by decide)).elim

variable (K : Type) [Field K] [NumberField K]

theorem seven_pid [IsCyclotomicExtension {7} ℚ K] : IsPrincipalIdealRing (𝓞 K) := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  rintro q _ pq P ⟨pP,lP⟩ le
  have : Fact q.Prime := ⟨pq⟩
  by_cases e : q = 7
  · subst q
    rw [eq_span_zeta_sub_one_of_liesOver' 7 K (zeta_spec 7 ℚ K) P]
    exact ⟨_,rfl⟩
  have b : q ^ (P.inertiaDeg ℤ) ≤ 4 := le.trans (bound_seven K)
  obtain ⟨gt,h⟩ := norm_residue K P e
  omega

theorem eleven_pid [IsCyclotomicExtension {11} ℚ K] : IsPrincipalIdealRing (𝓞 K) := by
  have : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  rintro q _ pq P ⟨pP,lP⟩ le
  have : Fact q.Prime := ⟨pq⟩
  by_cases e : q = 11
  · subst q
    rw [eq_span_zeta_sub_one_of_liesOver' 11 K (zeta_spec 11 ℚ K) P]
    exact ⟨_,rfl⟩
  have b : q ^ (P.inertiaDeg ℤ) ≤ 59 := le.trans (bound_eleven K)
  obtain ⟨gt,h⟩ := norm_residue K P e
  have u := residue23 pq gt b h
  subst q
  exact choose_generator P

end ShortCyclo
end

/- PrimeLattice -/
section
namespace PrimeMotion
open Module Polynomial Shortest IsCyclotomicExtension
variable {V : Type} [AddCommGroup V] [Module ℚ V]

def step (g : V ≃ₗ[ℚ] V) : Module.End ℚ (moved g) :=
  g.toLinearMap.restrict (fun _ hx => moved_stable hx)

theorem step_pow (g : V ≃ₗ[ℚ] V) (i : ℕ) (x : moved g) :
    ((step g ^ i) x).val = (g^i) x.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',pow_succ']
    exact congrArg g ih

theorem step_sum {g : V ≃ₗ[ℚ] V} {p : ℕ} (pow : g^p = 1) :
    ∑ i ∈ Finset.range p, step g ^ i = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [LinearMap.sum_apply,Submodule.coe_sum]
  simp only [step_pow]
  obtain ⟨y,hy⟩ := x.property
  let a (i : ℕ) := (g^i) y
  change y - g y = x.val at hy
  rw [← hy]
  change ∑ i ∈ Finset.range p, (g ^ i) (y - g y) = 0
  have f (i : ℕ) : (g^i) (y - g y) = a i - a (i+1) := by
    unfold a
    rw [map_sub,pow_succ]
    rfl
  simp only [f]
  rw [Finset.sum_range_sub']
  unfold a
  rw [pow,pow_zero,sub_self]

theorem field_representation {p : ℕ} [pr : Fact p.Prime] {g : V ≃ₗ[ℚ] V}
    (pow : g^p = 1) {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p) :
    ∃ ρ : K →ₐ[ℚ] Module.End ℚ (moved g), ρ z = step g := by
  let b := hz.powerBasis ℚ
  have gen : b.gen = z := hz.powerBasis_gen ℚ
  have h : aeval (step g) (minpoly ℚ b.gen) = 0 := by
    rw [gen,← hz.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat pr.out.pos),cyclotomic_prime,map_sum]
    simp only [map_pow,aeval_X]
    exact step_sum pow
  exact ⟨b.lift _ h,gen ▸ b.lift_gen _ h⟩

theorem single_copy {K W : Type} [Field K] [NumberField K]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [Nontrivial W]
    (ρ : K →ₐ[ℚ] Module.End ℚ W) (small : finrank ℚ W < 2 * finrank ℚ K) :
    finrank ℚ K = finrank ℚ W := by
  let : Module K W := Module.compHom W ρ.toRingHom
  have : IsScalarTower ℚ K W := by
    apply IsScalarTower.of_algebraMap_smul
    intro q x
    change ρ (algebraMap ℚ K q) x = q • x
    rw [ρ.commutes]
    rfl
  have mul := Module.finrank_mul_finrank ℚ K W
  have pos : 0 < finrank ℚ W := finrank_pos
  have e : finrank K W = 1 := by
    rcases Nat.eq_zero_or_pos (finrank K W) with h|h
    · rw [h,mul_zero] at mul
      omega
    by_contra ne
    have ge : 2 ≤ finrank K W := by omega
    nlinarith [Nat.mul_le_mul_left (finrank ℚ K) ge]
  rwa [e,mul_one] at mul

theorem identify {K W : Type} [Field K] [NumberField K]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [Nontrivial W]
    (ρ : K →ₐ[ℚ] Module.End ℚ W) (small : finrank ℚ W < 2 * finrank ℚ K) :
    ∃ f : K ≃ₗ[ℚ] W, ∀ a b : K, f (a*b) = ρ a (f b) := by
  obtain ⟨v,nv⟩ := exists_ne (0 : W)
  let f : K →ₗ[ℚ] W := (LinearMap.applyₗ v).comp ρ.toLinearMap
  have mul (a b : K) : f (a*b) = ρ a (f b) := by
    change ρ (a*b) v = ρ a (ρ b v)
    rw [map_mul]
    rfl
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    by_contra ne
    apply nv
    have h := mul x⁻¹ x
    rw [inv_mul_cancel₀ ne,hx,map_zero] at h
    change ρ 1 v = 0 at h
    rwa [map_one] at h
  have top : LinearMap.range f = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,LinearMap.finrank_range_of_inj inj,single_copy ρ small]
  exact ⟨LinearEquiv.ofBijective f ⟨inj,LinearMap.range_eq_top.mp top⟩,mul⟩

end PrimeMotion
namespace PrimeMotion
open Module NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat
open scoped nonZeroDivisors
variable {V K : Type} [AddCommGroup V] [Module ℚ V]
  [Field K] [NumberField K] {p : ℕ} [NeZero p] [IsCyclotomicExtension {p} ℚ K]
  {z : K}

theorem stable_integer (hz : IsPrimitiveRoot z p)
    (F : K →ₗ[ℚ] V) (L : Submodule ℤ V)
    (stable : ∀ x, F x ∈ L → F (z * x) ∈ L)
    (a : 𝓞 K) : ∀ x, F x ∈ L → F (a • x) ∈ L := by
  have mem : a ∈ Algebra.adjoin ℤ ({hz.toInteger} : Set (𝓞 K)) := by
    rw [adjoin_singleton_eq_top hz]
    trivial
  induction mem using Algebra.adjoin_induction with
  | mem w hw =>
    obtain rfl : w = hz.toInteger := hw
    intro x h
    rw [Algebra.smul_def]
    change F (z * x) ∈ L
    exact stable x h
  | algebraMap i =>
    intro x h
    rw [IsScalarTower.algebraMap_smul,map_zsmul]
    exact L.smul_mem _ h
  | add a b _ _ ia ib =>
    intro x h
    rw [add_smul,map_add]
    exact L.add_mem (ia x h) (ib x h)
  | mul a b _ _ ia ib =>
    intro x h
    rw [mul_smul]
    exact ia _ (ib _ h)

omit [NeZero p] [IsCyclotomicExtension {p} ℚ K] in
theorem fg_pullback (F : K →ₗ[ℚ] V) (inj : Function.Injective F)
    (L : Submodule ℤ V) [Module.Finite ℤ L]
    (A : Submodule (𝓞 K) K) (mem : ∀ x ∈ A, F x ∈ L) :
    A.FG := by
  let f : (A.restrictScalars ℤ) →ₗ[ℤ] L :=
    ((F.restrictScalars ℤ).comp (A.restrictScalars ℤ).subtype).codRestrict L
      (fun x => mem _ x.property)
  have fi : Function.Injective f := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  have fin : Module.Finite ℤ (A.restrictScalars ℤ) := Module.Finite.of_injective f fi
  exact Submodule.FG.of_restrictScalars ℤ (Submodule.FG.of_finite (N:=A.restrictScalars ℤ))

theorem gen_integer [IsPrincipalIdealRing (𝓞 K)] (hz : IsPrimitiveRoot z p)
    (F : K →ₗ[ℚ] V) (inj : Function.Injective F)
    (L : Submodule ℤ V) [Module.Finite ℤ L]
    (stable : ∀ x, F x ∈ L → F (z * x) ∈ L)
    (nonzero : ∃ x : K, F x ∈ L ∧ x ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ F b ∈ L ∧ ∀ x, F x ∈ L → ∃ a : 𝓞 K, a • b = x := by
  let A : Submodule (𝓞 K) K :=
    { carrier := {x | F x ∈ L}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change F (x+y) ∈ L
        rw [map_add]
        exact L.add_mem hx hy
      smul_mem' := fun a {x} hx => stable_integer hz F L stable a x hx }
  have fg := fg_pullback F inj L A (fun _ h => h)
  let I : FractionalIdeal (𝓞 K)⁰ K := ⟨A,FractionalIdeal.isFractional_of_fg fg⟩
  have pr : A.IsPrincipal := I.isPrincipal
  obtain ⟨b,e⟩ := Submodule.isPrincipal_iff A |>.mp pr
  have claim (x : K) (h : F x ∈ L) : ∃ a : 𝓞 K, a • b = x :=
    Submodule.mem_span_singleton.mp (show x ∈ Submodule.span (𝓞 K) {b} from e ▸ (show x ∈ A from h))
  have mb : b ∈ A := by rw [e];exact Submodule.mem_span_singleton_self _
  refine ⟨b,?_,mb,claim⟩
  intro h
  obtain ⟨x,hx,nx⟩ := nonzero
  obtain ⟨a,ha⟩ := claim x hx
  rw [h,smul_zero] at ha
  exact nx ha.symm

end PrimeMotion
namespace PrimeMotion
open Module NumberField IsCyclotomicExtension Shortest
variable {V K : Type} [AddCommGroup V] [Module ℚ V]
  [Field K] [NumberField K] {p : ℕ} [pr : Fact p.Prime]
  [IsCyclotomicExtension {p} ℚ K] {z : K}

noncomputable def scaleField (b : K) (nb : b ≠ 0) : K ≃ₗ[ℚ] K where
  toFun x := x*b
  invFun x := x*b⁻¹
  map_add' x y := add_mul _ _ _
  map_smul' c x := smul_mul_assoc _ _ _
  left_inv x := by simp only [mul_assoc,mul_inv_cancel₀ nb,mul_one]
  right_inv x := by simp only [mul_assoc,inv_mul_cancel₀ nb,mul_one]

noncomputable def cyclic (g : V ≃ₗ[ℚ] V) (v : V) : Submodule ℤ V :=
  Submodule.span ℤ (Set.range (fun i : ℕ => (g^i) v))

theorem mem_cyclic (g : V ≃ₗ[ℚ] V) (v : V) : v ∈ cyclic g v :=
  Submodule.subset_span ⟨0,rfl⟩

theorem cyclic_stable (g : V ≃ₗ[ℚ] V) (v : V) :
    ∀ x ∈ cyclic g v, g x ∈ cyclic g v := by
  have h : cyclic g v ≤ (cyclic g v).comap (g.toLinearMap.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change g ((g^i) v) ∈ cyclic g v
    exact Submodule.subset_span ⟨i+1,by change (g^(i+1)) v = _; rw [pow_succ'];rfl⟩
  exact fun _ hx => h hx

theorem coordinate_basis (hz : IsPrimitiveRoot z p)
    {g : V ≃ₗ[ℚ] V} (f : K ≃ₗ[ℚ] moved g)
    (act : ∀ a : K, (f (z*a)).val = g (f a).val)
    {b : K} (nb : b ≠ 0) :
    ∃ (d : ℕ) (B : Basis (Fin d) ℚ (moved g)),
      d + 1 = p ∧ ∀ i, (B i).val = (g^(i.val+1)) (f b).val := by
  let pb := hz.powerBasis ℚ
  let S := scaleField (z*b) (mul_ne_zero (hz.ne_zero pr.out.ne_zero) nb)
  have sz : pb.dim + 1 = p := by
    have eq := finrank_eq_card_basis pb.basis
    rw [IsCyclotomicExtension.finrank (n:=p) K (Polynomial.cyclotomic.irreducible_rat pr.out.pos),
      Nat.totient_prime pr.out,Fintype.card_fin] at eq
    have := pr.out.pos
    omega
  have pow (i : ℕ) : (f (z^i*b)).val = (g^i) (f b).val := by
    induction i with
    | zero => rw [pow_zero,one_mul,pow_zero];rfl
    | succ i ih =>
      rw [pow_succ',mul_assoc,act,ih,pow_succ']
      rfl
  refine ⟨pb.dim,pb.basis.map (S.trans f),sz,?_⟩
  intro i
  rw [Basis.map_apply,pb.basis_eq_pow,show pb.gen = z from hz.powerBasis_gen ℚ]
  change (f (z^i.val * (z*b))).val = _
  rw [← mul_assoc,← pow_succ,pow]

variable [FiniteDimensional ℚ V]

theorem lattice_basis [IsPrincipalIdealRing (𝓞 K)]
    (hz : IsPrimitiveRoot z p) {g : V ≃ₗ[ℚ] V} (pow : g^p = 1)
    (small : finrank ℚ (moved g) < 2*(p-1))
    (L : Submodule ℤ V) [Module.Finite ℤ L]
    (stable : ∀ x ∈ L, g x ∈ L)
    (nonzero : ∃ x ∈ moved g, x ∈ L ∧ x ≠ 0) :
    ∃ (v : V) (d : ℕ) (B : Basis (Fin d) ℚ (moved g)),
      v ∈ L ∧ v ∈ moved g ∧ (∀ y ∈ moved g, y ∈ L → y ∈ cyclic g v) ∧
      d + 1 = p ∧ ∀ i, (B i).val = (g^(i.val+1)) v := by
  obtain ⟨x,mx,lx,nx⟩ := nonzero
  have : Nontrivial (moved g) := ⟨⟨x,mx⟩,0,fun h => nx (congrArg Subtype.val h)⟩
  obtain ⟨ρ,hρ⟩ := field_representation pow hz
  have rank : finrank ℚ K = p-1 := by
    rw [IsCyclotomicExtension.finrank (n:=p) K (Polynomial.cyclotomic.irreducible_rat pr.out.pos),
      Nat.totient_prime pr.out]
  obtain ⟨f,hf⟩ := identify ρ (by rw [rank]; exact small)
  let F : K →ₗ[ℚ] V := (moved g).subtype.comp f.toLinearMap
  have act (a : K) : F (z*a) = g (F a) := by
    change (f (z*a)).val = g (f a).val
    rw [hf,hρ]
    rfl
  have inj : Function.Injective F := fun _ _ h => f.injective (Subtype.ext h)
  have comp (S : Submodule ℤ V) (st : ∀ y ∈ S, g y ∈ S) (a : K) (mem : F a ∈ S) :
      F (z*a) ∈ S := by rw [act];exact st _ mem
  obtain ⟨t,ht⟩ := f.surjective ⟨x,mx⟩
  have ht' : F t = x := congrArg Subtype.val ht
  have nz : t ≠ 0 := fun e => nx (by rw [← ht',e,map_zero])
  obtain ⟨b,nb,lb,gen⟩ := gen_integer hz F inj L (comp L stable) ⟨t,ht'.symm ▸ lx,nz⟩
  obtain ⟨d,B,e,r⟩ := coordinate_basis hz f act nb
  refine ⟨F b,d,B,lb,(f b).property,?_,e,r⟩
  intro y my ly
  obtain ⟨a,ha⟩ := f.surjective ⟨y,my⟩
  have eq : F a = y := congrArg Subtype.val ha
  obtain ⟨u,hu⟩ := gen a (eq.symm ▸ ly)
  have h := stable_integer hz F _ (comp _ (cyclic_stable g (F b))) u b (mem_cyclic g _)
  rwa [hu,eq] at h

end PrimeMotion
namespace PrimeMotion
open Module Equiv

theorem rev_six : Perm.sign (Fin.revPerm (n:=6)) = -1 := by
  have h : (Fin.revPerm (n:=6)) = swap 0 5 * swap 1 4 * swap 2 3 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  rw [h,map_mul,map_mul,Perm.sign_swap (by decide : (0:Fin 6) ≠ 5),
    Perm.sign_swap (by decide : (1:Fin 6) ≠ 4),Perm.sign_swap (by decide : (2:Fin 6) ≠ 3)]
  simp

theorem rev_ten : Perm.sign (Fin.revPerm (n:=10)) = -1 := by
  have h : (Fin.revPerm (n:=10)) =
      swap 0 9 * swap 1 8 * swap 2 7 * swap 3 6 * swap 4 5 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  rw [h,map_mul,map_mul,map_mul,map_mul,Perm.sign_swap (by decide : (0:Fin 10) ≠ 9),
    Perm.sign_swap (by decide : (1:Fin 10) ≠ 8),Perm.sign_swap (by decide : (2:Fin 10) ≠ 7),
    Perm.sign_swap (by decide : (3:Fin 10) ≠ 6),Perm.sign_swap (by decide : (4:Fin 10) ≠ 5)]
  simp

variable {W : Type} [AddCommGroup W] [Module ℚ W] {d : ℕ}

noncomputable def mirror (b : Basis (Fin d) ℚ W) : W ≃ₗ[ℚ] W :=
  b.equiv b Fin.revPerm

theorem mirrored (b : Basis (Fin d) ℚ W) (i : Fin d) :
    mirror b (b i) = b i.rev := b.equiv_apply _ _ _

theorem mirror_det (b : Basis (Fin d) ℚ W)
    (sg : Perm.sign (Fin.revPerm (n:=d)) = -1) :
    LinearEquiv.det (mirror b) ≠ 1 := by
  have : FiniteDimensional ℚ W := Module.Finite.of_basis b
  let T := b.equiv b Fin.revPerm
  have mat : ((LinearMap.toMatrix b b) T.toLinearMap) =
      (1 : Matrix (Fin d) (Fin d) ℚ).submatrix id Fin.revPerm := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr (T (b j)) i = _
    rw [show T (b j) = b (Fin.revPerm j) from b.equiv_apply _ _ _,Basis.repr_self_apply,
      Matrix.submatrix_apply,Matrix.one_apply]
    simp [eq_comm]
  intro h
  have t := congrArg (fun z : ℚˣ => (z:ℚ)) h
  change (LinearEquiv.det T : ℚ) = 1 at t
  rw [LinearEquiv.coe_det,← LinearMap.det_toMatrix b,mat,Matrix.det_permute',sg,Matrix.det_one] at t
  norm_num at t

end PrimeMotion
namespace PrimeMotion
open Module FreeJordan Shortest BinaryPlane SongBlocks
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

theorem perp (g : G) {x y : V} (hx : x ∈ fixed g.val) (hy : y ∈ moved g.val) :
    Q.B x y = 0 := by
  obtain ⟨z,rfl⟩ := hy
  change Q.B x (z - g.val z) = 0
  have h := Q.inv g x z
  rw [fixed_iff.mp hx] at h
  rw [map_sub,h,sub_self]

include Q in
theorem perp_disjoint (g : G) :
    Disjoint (fixed g.val) (moved g.val) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  by_contra ne
  exact (Q.positive x ne).ne' (perp Q g hx hy)

variable [FiniteDimensional ℚ V]

include Q in
theorem complementary (g : G) : IsCompl (fixed g.val) (moved g.val) := by
  have dis := perp_disjoint Q g
  refine ⟨dis,codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_of_le_of_finrank_le le_top
  have dim : finrank ℚ (moved g.val) + finrank ℚ (fixed g.val) = finrank ℚ V :=
    LinearMap.finrank_range_add_finrank_ker _
  have t := Submodule.finrank_sup_add_finrank_inf_eq (fixed g.val) (moved g.val)
  rw [disjoint_iff.mp dis,finrank_bot] at t
  rw [finrank_top]
  omega

theorem extend (g : G) (T : moved g.val ≃ₗ[ℚ] moved g.val)
    (isom : ∀ w : moved g.val, Q.B (T w).val (T w).val = Q.B w.val w.val) :
    ∃ A : V ≃ₗ[ℚ] V, LinearEquiv.det A = LinearEquiv.det T ∧
      (∀ x : V, Q.B (A x) (A x) = Q.B x x) ∧
      (∀ u ∈ fixed g.val, A u = u) ∧
      ∀ w : moved g.val, A w.val = (T w).val := by
  let e := (fixed g.val).prodEquivOfIsCompl (moved g.val) (complementary Q g)
  let A := e.symm.trans (((1 : fixed g.val ≃ₗ[ℚ] fixed g.val).prodCongr T).trans e)
  have pair (u : fixed g.val) (w : moved g.val) :
      A (u.val+w.val) = u.val + (T w).val := by
    change A (e (u,w)) = _
    unfold A
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨A,block_det_right e T,?_,?_,?_⟩
  · intro x
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective x
    change Q.B (A (u.val+w.val)) (A (u.val+w.val)) = Q.B (u.val+w.val) (u.val+w.val)
    rw [pair,Q.sum_rule,Q.sum_rule,perp Q g u.property (T w).property,
      perp Q g u.property w.property,isom]
  · intro u hu
    simpa using pair ⟨u,hu⟩ 0
  intro w
  simpa using pair 0 w

omit [FiniteDimensional ℚ V] in
theorem onto_symmetry
    (A : V ≃ₗ[ℚ] V) (isom : ∀ x, Q.B (A x) (A x) = Q.B x x)
    (stable : ∀ x ∈ Q.S, A x ∈ Q.L)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    A ∈ G := by
  obtain ⟨v,hv⟩ := Q.nonempty
  have eq := full_symmetries G mx ir Q.finite ⟨v,hv,Q.ne hv⟩ (fun k _ => Q.act k)
  rw [eq]
  exact symmetry Q.finite (fun y hy => ⟨stable y hy,(isom y).trans hy.2⟩)

end PrimeMotion
end

/- MovingPrimes -/
section
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

include Q in
theorem projection [FiniteDimensional ℚ V] (g : G) :
    ∃ P : V →ₗ[ℚ] V, (∀ x, P x ∈ moved g.val) ∧
      (∀ x, x - P x ∈ fixed g.val) ∧ ∀ x, P (g.val x) = g.val (P x) := by
  let e := (fixed g.val).prodEquivOfIsCompl (moved g.val) (complementary Q g)
  let p := ((LinearMap.snd ℚ (fixed g.val) (moved g.val)).comp e.symm.toLinearMap)
  let P := (moved g.val).subtype.comp p
  have range (x : V) : P x ∈ moved g.val := (p x).property
  have rest (x : V) : x - P x ∈ fixed g.val := by
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective x
    have b : P (e (u,w)) = w.val :=
      congrArg (fun t : fixed g.val × moved g.val => t.2.val) (e.symm_apply_apply (u,w))
    rw [b]
    change u.val + w.val - w.val ∈ _
    rw [add_sub_cancel_right]
    exact u.property
  refine ⟨P,range,rest,?_⟩
  intro x
  apply sub_eq_zero.mp
  apply (Submodule.disjoint_def.mp (perp_disjoint Q g))
  · have a := fixed_iff.mp (rest x)
    have b := (fixed g.val).sub_mem (rest x) (rest (g.val x))
    rw [map_sub] at a
    rw [← a] at b
    convert b using 1
    abel
  exact (moved g.val).sub_mem (range _) (moved_stable (range x))

theorem integral_span (g : G) (x : V)
    (h : x ∈ Submodule.span ℤ Q.S) :
    g.val x ∈ Submodule.span ℤ Q.S := by
  have stable : Submodule.span ℤ Q.S ≤
      (Submodule.span ℤ Q.S).comap (g.val.toLinearMap.restrictScalars ℤ) :=
    Submodule.span_le.mpr (fun _ hx => Submodule.subset_span (Q.act g hx))
  exact stable h

theorem moving_point
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) (ng : g ≠ 1) : ∃ y ∈ Q.S, y ≠ g.val y := by
  obtain ⟨v,hv⟩ := Q.nonempty
  have hS : G ≤ symmetries Q.S := fun _ hg => symmetry Q.finite fun _ =>
    Q.act ⟨_,hg⟩
  have top : Submodule.span ℚ Q.S = ⊤ := by
    rcases ir _ (span_stable G hS) with b|t
    · have h : v ∈ Submodule.span ℚ Q.S := Submodule.subset_span hv
      rw [b,Submodule.mem_bot] at h
      exact (Q.ne hv h).elim
    exact t
  by_contra! bad
  apply ng
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact LinearMap.ext_on top (fun x h => (bad x h).symm)

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n d : ℕ} (Q : Shell G n)

theorem mirror_isometry {g : G} {v : V} (b : Basis (Fin d) ℚ (moved g.val))
    (pow : g.val^(d+1) = 1) (label : ∀ i, (b i).val = (g.val^(i.val+1)) v) :
    ∀ w : moved g.val, Q.B (mirror b w).val (mirror b w).val = Q.B w.val w.val := by
  have back (i : Fin d) : (g.val^(i.val+1)) (b i.rev).val = v := by
    rw [label]
    change (g.val^(i.val+1) * g.val^(i.rev.val+1)) v = v
    rw [← pow_add,Fin.val_rev,show i.val+1+(d-(i.val+1)+1) = d+1 by omega,pow]
    rfl
  have moved_back (i j : Fin d) :
      (g.val^(i.val+1+j.val+1)) (b i.rev).val = (b j).val := by
    rw [show i.val+1+j.val+1=j.val+1+(i.val+1) by omega,pow_add]
    change (g.val^(j.val+1)) ((g.val^(i.val+1)) (b i.rev).val) = _
    rw [back,label]
  have a (i j : Fin d) :
      Q.B (mirror b (b i)).val (mirror b (b j)).val = Q.B (b i).val (b j).val := by
    rw [mirrored,mirrored,← Q.inv (g^(i.val+1+j.val+1)),Subgroup.coe_pow,moved_back]
    rw [show i.val+1+j.val+1=j.val+1+i.val+1 by omega,moved_back]
    exact Q.symm _ _
  intro x
  have f (i : Fin d) :
      Q.B (mirror b (b i)).val (mirror b x).val = Q.B (b i).val x.val := by
    rw [← b.sum_repr x]
    simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,a]
  have second (y : moved g.val) :
      Q.B (mirror b y).val (mirror b x).val = Q.B y.val x.val := by
    rw [← b.sum_repr y]
    simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      LinearMap.sum_apply,LinearMap.smul_apply,f]
  exact second x

theorem sum_orbit {g : V ≃ₗ[ℚ] V} {v : V} (mv : v ∈ moved g)
    (b : Basis (Fin d) ℚ (moved g))
    (pow : g^(d+1) = 1) (label : ∀ i, (b i).val = (g^(i.val+1)) v) :
    (∑ i, (b i).val) + v = 0 := by
  let x : moved g := ⟨v,mv⟩
  have e := congrArg (fun t : Module.End ℚ (moved g) => (t x).val) (step_sum pow)
  change ((∑ i ∈ Finset.range (d+1), step g ^ i) x).val = 0 at e
  rw [LinearMap.sum_apply,Submodule.coe_sum] at e
  simp only [step_pow] at e
  rw [Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range] at e
  simp only [label]
  exact e

theorem mirror_powers {g : V ≃ₗ[ℚ] V} {v : V} (mv : v ∈ moved g)
    (b : Basis (Fin d) ℚ (moved g))
    (pow : g^(d+1) = 1) (label : ∀ i, (b i).val = (g^(i.val+1)) v)
    (A : V ≃ₗ[ℚ] V) (ext : ∀ w : moved g, A w.val = (mirror b w).val) :
    ∀ k : ℕ, ∃ j : ℕ, A ((g^k) v) = (g^j) v := by
  have acts (i : Fin d) : A (b i).val = (b (Fin.revPerm i)).val := by rw [ext,mirrored]; rfl
  have same : A v = v := by
    have s := sum_orbit mv b pow label
    have u := congrArg A s
    rw [map_add,map_sum,map_zero] at u
    simp only [acts] at u
    rw [Equiv.sum_comp Fin.revPerm (fun i => (b i).val)] at u
    exact add_left_cancel (u.trans s.symm)
  intro k
  have eq : g^k = g^(k%(d+1)) := by
    conv_lhs => rw [← Nat.mod_add_div k (d+1),pow_add,pow_mul,pow,one_pow,mul_one]
  rw [eq]
  rcases Nat.eq_zero_or_pos (k%(d+1)) with e|h
  · exact ⟨0,by rw [e];exact same⟩
  let i : Fin d := ⟨k%(d+1)-1,by have := Nat.mod_lt k (by omega : 0 < d+1);omega⟩
  have z : k%(d+1) = i.val+1 := by unfold i;simp;omega
  refine ⟨(Fin.revPerm i).val+1,?_⟩
  rw [z,← label,acts,label]

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

theorem fixed_pow {g : V ≃ₗ[ℚ] V} {x : V} (h : x ∈ fixed g) (i : ℕ) :
    (g^i) x = x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ']
    change g ((g^i) x) = x
    rw [ih,fixed_iff.mp h]

theorem cyclic_displacement {g : V ≃ₗ[ℚ] V} (A : V ≃ₗ[ℚ] V)
    (L : Submodule ℤ V) (stable : ∀ y ∈ L, g y ∈ L)
    (v y : V) (ly : y ∈ L) (rest : y-v ∈ fixed g)
    (perm : ∀ k : ℕ, ∃ j : ℕ, A ((g^k) v) = (g^j) v) :
    ∀ w ∈ cyclic g v, A w - w ∈ L := by
  have act (i : ℕ) : (g^i) y ∈ L := by
    induction i with
    | zero => exact ly
    | succ i ih =>
      rw [pow_succ']
      exact stable _ ih
  have e (i : ℕ) : (g^i) y - (g^i) v = y-v := by
    rw [← map_sub]
    exact fixed_pow rest _
  let D : V →ₗ[ℤ] V := (A.toLinearMap - LinearMap.id).restrictScalars ℤ
  have sub : cyclic g v ≤ L.comap D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := perm i
    change A ((g^i) v) - (g^i) v ∈ L
    rw [hj]
    have eq : (g^j) v - (g^i) v = (g^j) y - (g^i) y := by
      have q : (g^j) v = (g^j) y - (y-v) := by rw [← e j];abel
      have u : (g^i) v = (g^i) y - (y-v) := by rw [← e i];abel
      rw [q,u]
      abel
    rw [eq]
    exact L.sub_mem (act _) (act _)
  exact fun _ hw => sub hw

theorem lift_symmetry (g : G) (A : V ≃ₗ[ℚ] V)
    (P : V →ₗ[ℚ] V) (rest : ∀ x, x - P x ∈ fixed g.val)
    (v y : V) (ly : y ∈ Submodule.span ℤ Q.S) (py : P y = v)
    (incl : ∀ x ∈ Q.S, P x ∈ cyclic g.val v)
    (fix : ∀ u ∈ fixed g.val, A u = u)
    (perm : ∀ k : ℕ, ∃ j : ℕ, A ((g.val^k) v) = (g.val^j) v) :
    ∀ x ∈ Q.S, A x ∈ Q.L := by
  have sub : Submodule.span ℤ Q.S ≤ Q.L := Submodule.span_le.mpr fun _ hx => hx.1
  have h := cyclic_displacement A _ (integral_span Q g) v y ly (by rw [← py];exact rest _) perm
  intro x hx
  have z := fix _ (rest x)
  rw [map_sub] at z
  have a : A x = (A (P x) - P x) + x := by
    rw [sub_eq_iff_eq_add.mp z]
    abel
  rw [a]
  exact Q.L.add_mem (sub (h _ (incl x hx))) hx.1

end PrimeMotion
namespace PrimeMotion
open Module Shortest NumberField IsCyclotomicExtension BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem double_motion {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    [IsPrincipalIdealRing (𝓞 K)] {z : K} (hz : IsPrimitiveRoot z p)
    (neg : ∀ d : ℕ, d+1 = p → Equiv.Perm.sign (Fin.revPerm (n:=d)) = -1)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ H : Subgroup (V ≃ₗ[ℚ] V), Finite H → G ≤ H → G = H)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) (pow : g^p = 1) (ng : g ≠ 1) :
    2*(p-1) ≤ finrank ℚ (moved g.val) := by
  by_contra! small
  have : Nontrivial V := by
    by_contra! h
    exact ng (Subtype.ext (LinearEquiv.ext fun x => Subsingleton.elim _ _))
  obtain ⟨Q⟩ := exists_shell rfl (finrank_pos_iff.mpr this) G
  obtain ⟨P,range,rest,comm⟩ := projection Q g
  let L := Submodule.span ℤ Q.S
  let U := L.map (P.restrictScalars ℤ)
  have fin : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ Q.finite
  have fu : Module.Finite ℤ U := Module.Finite.map _ _
  have stable : ∀ x ∈ U, g.val x ∈ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨g.val y,integral_span Q g y hy,comm y⟩
  have sub (x) (hx : x ∈ Q.S) : P x ∈ U := ⟨x,Submodule.subset_span hx,rfl⟩
  have nz : ∃ x ∈ moved g.val, x ∈ U ∧ x ≠ 0 := by
    obtain ⟨x,hx,ne⟩ := moving_point Q ir g ng
    refine ⟨P x,range x,sub _ hx,fun e => ne ?_⟩
    have h := rest x
    rw [e,sub_zero] at h
    exact (fixed_iff.mp h).symm
  have lift : g.val^p = 1 := congrArg G.subtype pow
  obtain ⟨v,d,b,lv,mv,gen,eq,label⟩ := lattice_basis hz lift small U stable nz
  have pwr : g.val^(d+1) = 1 := by rw [eq,lift]
  obtain ⟨A,da,form,fix,ext⟩ := extend Q g (mirror b) (mirror_isometry Q b pwr label)
  obtain ⟨y,hy,py⟩ := lv
  have ok := lift_symmetry Q g A P rest v y hy py
    (fun x hx => gen _ (range _) (sub x hx)) fix (mirror_powers mv b pwr label A ext)
  have mem := onto_symmetry Q A form ok mx ir
  exact mirror_det b (neg d eq) (da.symm.trans (det _ mem))

theorem seven_motion (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ H : Subgroup (V ≃ₗ[ℚ] V), Finite H → G ≤ H → G = H)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) (pow : g^7 = 1) (ng : g ≠ 1) :
    12 ≤ finrank ℚ (moved g.val) := by
  let K := CyclotomicField 7 ℚ
  have : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have : NumberField K := IsCyclotomicExtension.numberField {7} ℚ K
  have : IsPrincipalIdealRing (𝓞 K) := ShortCyclo.seven_pid K
  refine double_motion (zeta_spec 7 ℚ K) ?_ det mx ir g pow ng
  intro d e
  rw [show d = 6 by omega]
  exact rev_six

theorem eleven_motion (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ H : Subgroup (V ≃ₗ[ℚ] V), Finite H → G ≤ H → G = H)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) (pow : g^11 = 1) (ng : g ≠ 1) :
    20 ≤ finrank ℚ (moved g.val) := by
  let K := CyclotomicField 11 ℚ
  have : IsCyclotomicExtension {11} ℚ K := CyclotomicField.isCyclotomicExtension 11 ℚ
  have : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  have : NumberField K := IsCyclotomicExtension.numberField {11} ℚ K
  have : IsPrincipalIdealRing (𝓞 K) := ShortCyclo.eleven_pid K
  refine double_motion (zeta_spec 11 ℚ K) ?_ det mx ir g pow ng
  intro d e
  rw [show d = 10 by omega]
  exact rev_ten

end PrimeMotion
end

/- QuarterTurn -/
section
namespace Shortest
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ}
namespace Shell
variable (Q : Shell G n)

theorem square_pair {U : Submodule ℚ V} {x y : V}
    (lx : x ∈ Q.L) (ly : y ∈ Q.L)
    (sh : ∀ w ∈ U, w ∈ Q.L → 4 * Q.B w w ≤ 3 * Q.B x x → w = 0)
    (span : U = Submodule.span ℚ ({x,y} : Set V))
    (sy : Q.B y y = Q.B x x) (ang : Q.B x y = 0)
    {z : V} (hz : z ∈ U) (lz : z ∈ Q.L) :
    ∃ a b : ℤ, (a : ℚ) • x + (b : ℚ) • y = z := by
  rw [span] at hz
  obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp hz
  let c := a - (round a : ℚ)
  let d := b - (round b : ℚ)
  let w := c • x + d • y
  have hw : w ∈ U := by
    rw [span]
    exact Submodule.mem_span_pair.mpr ⟨c,d,rfl⟩
  have eq : w = z - ((round a : ℚ) • x + (round b : ℚ) • y) := by
    rw [← e]
    dsimp [w,c,d]
    module
  have lw : w ∈ Q.L := by
    rw [eq,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact Q.L.sub_mem lz (Q.L.add_mem (Q.L.smul_mem _ lx) (Q.L.smul_mem _ ly))
  have neg : 0 ≤ Q.B x x := by
    by_cases h : x = 0
    · simp [h]
    exact (Q.positive _ h).le
  have small : 4 * Q.B w w ≤ 3 * Q.B x x := by
    have h : 4 * (c*c + d*d) ≤ 3 := by
      have ac : |c| ≤ 1/2 := abs_sub_round a
      have ad : |d| ≤ 1/2 := abs_sub_round b
      obtain ⟨cl,cu⟩ := abs_le.mp ac
      obtain ⟨dl,du⟩ := abs_le.mp ad
      nlinarith [mul_nonneg (sub_nonneg.mpr cu) (sub_nonneg.mpr cl),
        mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr dl)]
    dsimp only [w]
    rw [Q.sum_rule]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sy,ang]
    linarith only [mul_le_mul_of_nonneg_right h neg]
  have zero := sh w hw lw small
  rw [eq] at zero
  exact ⟨_,_,(sub_eq_zero.mp zero).symm⟩

theorem square_geometry {g : G} {x : V} (sq : g.val (g.val x) = -x) :
    Q.B x (g.val x) = 0 ∧
    ∀ w, Q.B (x - g.val x) (w - g.val w) = 2 * Q.B x w := by
  have eq (w : V) : Q.B (g.val x) w = - Q.B x (g.val w) := by
    rw [← Q.inv g (g.val x) w,sq,map_neg]
    rfl
  constructor
  · have h := eq x
    rw [Q.symm (g.val x)] at h
    linarith
  intro w
  simp only [map_sub,LinearMap.sub_apply,Q.inv g]
  linarith [eq w]

variable [FiniteDimensional ℚ V]
end Shell
variable [FiniteDimensional ℚ V]
end Shortest
end

/- QuarterDivisor -/
section
namespace Quarter
open Module Shortest FreeJordan SongBlocks
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)}

omit [FiniteDimensional ℚ V] in
theorem supported {P Q : Submodule ℚ V} (compl : IsCompl P Q)
    {a : P ≃ₗ[ℚ] P} {h : V ≃ₗ[ℚ] V}
    (act : ∀ u : P, (a u).val = h u.val)
    (fix : ∀ w : Q, h w.val = w.val) :
    h = (P.prodEquivOfIsCompl Q compl).symm.trans
      ((a.prodCongr (1 : Q ≃ₗ[ℚ] Q)).trans (P.prodEquivOfIsCompl Q compl)) ∧
    moved h = (moved a).map P.subtype := by
  let e := P.prodEquivOfIsCompl Q compl
  constructor
  · ext x
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective x
    change h (e (u,w)) = e ((a.prodCongr (1 : Q ≃ₗ[ℚ] Q)) (e.symm (e (u,w))))
    rw [LinearEquiv.symm_apply_apply]
    change h (u.val + w.val) = (a u).val + w.val
    rw [map_add,act,fix]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective x
    refine ⟨u-a u,moved_mem _ _,?_⟩
    change u.val - (a u).val = u.val + w.val - h (u.val + w.val)
    rw [map_add,act,fix]
    abel
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  change u.val - (a u).val ∈ moved h
  rw [act]
  exact moved_mem _ _

end Quarter
namespace Quarter
open Subgroup

theorem inside_half {X : Type} [Group X] [Finite X] (pg : IsPGroup 2 X)
    (H : Subgroup X) (nt : H ≠ ⊤) :
    ∃ K : Subgroup X, H ≤ K ∧ K.index = 2 := by
  classical
  let S := {K : Subgroup X | H ≤ K ∧ K ≠ ⊤}
  obtain ⟨K,⟨le,ne⟩,maximal⟩ := S.toFinite.exists_maximal
    (show S.Nonempty from ⟨H,le_rfl,nt⟩)
  have mx : IsCoatom K := by
    refine ⟨ne,?_⟩
    intro L hl
    by_contra n
    exact hl.not_ge (maximal ⟨le.trans hl.le,n⟩ hl.le)
  have : Group.IsNilpotent X := pg.isNilpotent
  have : K.Normal := NormalizerCondition.normal_of_coatom K
    Group.normalizerCondition_of_isNilpotent mx
  refine ⟨K,le,?_⟩
  rw [index_eq_card]
  have card : Nat.card (X ⧸ K) ≠ 1 := by
    rw [← index_eq_card]
    exact mt index_eq_one.mp ne
  obtain ⟨m,hm⟩ := (pg.to_quotient K).exists_card_eq
  have dv : 2 ∣ Nat.card (X ⧸ K) := by
    rw [hm] at card ⊢
    cases m with
    | zero => exact (card rfl).elim
    | succ m => rw [pow_succ];exact dvd_mul_left _ _
  obtain ⟨g,ord⟩ := exists_prime_orderOf_dvd_card' 2 dv
  have ng : g ≠ 1 := by
    intro e
    rw [e,orderOf_one] at ord
    omega
  let f := QuotientGroup.mk' K
  have hf := QuotientGroup.mk'_surjective K
  have bot : comap f ⊥ = K := QuotientGroup.ker_mk' K
  have lt : K < comap f (zpowers g) := by
    refine lt_of_le_of_ne (bot.ge.trans (comap_mono bot_le)) ?_
    intro e
    have a := mem_zpowers g
    rw [← comap_injective hf (bot.trans e)] at a
    exact ng a
  have top : zpowers g = ⊤ := (comap_injective hf) ((mx.2 _ lt).trans (comap_top _).symm)
  have e := Nat.card_zpowers g
  rwa [top,card_top,ord] at e

end Quarter
namespace Quarter
open Module LowRank Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] {G : Subgroup (V ≃ₗ[ℚ] V)}

theorem reducible_half [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (im : HasBlocks G) :
    ∃ K : Subgroup G, K.index = 2 ∧ ∃ U : Submodule ℚ V, U ≠ ⊥ ∧ U ≠ ⊤ ∧
      ∀ g ∈ K, ∀ x ∈ U, g.val x ∈ U := by
  classical
  obtain ⟨t,u,ht,hu,e,move⟩ := im
  let j : Fin t := ⟨0,by omega⟩
  let k : Fin t := ⟨1,by omega⟩
  have jk : j ≠ k := by simp [j,k]
  let z : Fin u → ℚ := fun _ => 1
  have nz : z ≠ 0 := fun eq => one_ne_zero (congrFun eq ⟨0,hu⟩)
  let v (i : Fin t) := e.symm (fun a => if a = i then z else 0)
  have ev (i a : Fin t) : e (v i) a = if a = i then z else 0 := by simp [v]
  have nv (i : Fin t) : e (v i) i ≠ 0 := by simpa [ev] using nz
  let H : Subgroup G :=
    { carrier := {g | ∀ x, e (g.val x) j = 0 ↔ e x j = 0}
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun {a b} ha hb x => (ha (b.val x)).trans (hb x)
      inv_mem' := by
        intro a ha x
        have h := ha (a.val.symm x)
        rw [LinearEquiv.apply_symm_apply] at h
        exact h.symm }
  have proper : H ≠ ⊤ := by
    intro eq
    let L := LinearMap.ker ((LinearMap.proj j).comp e.toLinearMap)
    have inv : ∀ g ∈ G, ∀ x ∈ L, g x ∈ L := by
      intro g hg x hx
      have hm : (⟨g,hg⟩ : G) ∈ H := eq.symm ▸ mem_top _
      exact (hm x).mpr hx
    rcases ir L inv with b|s
    · have m : v k ∈ L := by
        change e (v k) j = 0
        simp [ev,jk]
      rw [b,Submodule.mem_bot] at m
      apply nv k
      rw [m,map_zero];rfl
    exact nv j (show v j ∈ L from s.symm ▸ Submodule.mem_top)
  obtain ⟨K,le,idx⟩ := inside_half pg H proper
  let U : Submodule ℚ V :=
    { carrier := {x | ∀ g : G, g ∉ K → e (g.val x) j = 0}
      add_mem' := by intro x y hx hy g ng; simp [hx g ng,hy g ng]
      zero_mem' := by intro g _;simp
      smul_mem' := by intro r x hx g ng;simp [hx g ng] }
  have incl : v j ∈ U := by
    intro g ng
    obtain ⟨σ,hσ⟩ := move _ g.property
    obtain ⟨a,ha⟩ := hσ j
    have off : σ j ≠ j := by
      intro eq
      apply ng
      apply le
      intro x
      rw [ha,eq,map_eq_zero_iff _ a.injective]
    rw [ha,ev,if_neg off,map_zero]
  refine ⟨K,idx,U,?_,?_,?_⟩
  · intro b
    rw [b,Submodule.mem_bot] at incl
    apply nv j
    rw [incl,map_zero];rfl
  · intro t
    obtain ⟨a,na,_⟩ := index_eq_two_iff_exists_notMem_and'.mp idx
    have h : a.val.symm (v j) ∈ U := t.symm ▸ Submodule.mem_top
    have m := h a na
    rw [LinearEquiv.apply_symm_apply] at m
    exact nv j m
  intro g hg x hx a na
  exact hx (a*g) (fun h => na ((mul_mem_iff_of_index_two idx).mp h |>.mpr hg))

end Quarter
namespace Quarter
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)}

theorem split_half (K : Subgroup G) (idx : K.index = 2)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (U : Submodule ℚ V) (nb : U ≠ ⊥) (nt : U ≠ ⊤)
    (st : ∀ g ∈ K, ∀ x ∈ U, g.val x ∈ U) :
    ∃ W : Submodule ℚ V, IsCompl U W ∧ finrank ℚ W = finrank ℚ U ∧
      ∀ g ∈ K, ∀ x ∈ W, g.val x ∈ W := by
  obtain ⟨a,na,_⟩ := index_eq_two_iff_exists_notMem_and'.mp idx
  let W := U.map a.val.toLinearMap
  have out (g : G) (ng : g ∉ K) (x : V) (hx : x ∈ U) : g.val x ∈ W := by
    have h : a⁻¹*g ∈ K := (mul_mem_iff_of_index_two idx).mpr
      (iff_of_false (fun e => na (K.inv_mem_iff.mp e)) ng)
    refine ⟨_,st _ h _ hx,?_⟩
    exact LinearEquiv.apply_symm_apply a.val (g.val x)
  have inside (g : G) (hg : g ∈ K) (x : V) (hx : x ∈ W) : g.val x ∈ W := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact out (g*a) (fun h => na ((mul_mem_iff_of_index_two idx).mp h |>.mp hg)) y hy
  have other (g : G) (ng : g ∉ K) (x : V) (hx : x ∈ W) : g.val x ∈ U := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact st (g*a) ((mul_mem_iff_of_index_two idx).mpr (iff_of_false ng na)) y hy
  refine ⟨W,?_,a.val.finrank_map_eq U,inside⟩
  have inf : U ⊓ W = ⊥ := by
    apply Or.resolve_right (ir _ ?_)
    · intro eq
      exact nt (top_unique (eq.ge.trans inf_le_left))
    intro g hg x hx
    by_cases h : (⟨g,hg⟩ : G) ∈ K
    · exact ⟨st _ h x hx.1,inside _ h x hx.2⟩
    exact ⟨other _ h x hx.2,out _ h x hx.1⟩
  have sup : U ⊔ W = ⊤ := by
    apply Or.resolve_left (ir _ ?_)
    · intro eq
      exact nb (bot_unique (le_sup_left.trans eq.le))
    intro g hg x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    by_cases h : (⟨g,hg⟩ : G) ∈ K
    · exact Submodule.mem_sup.mpr ⟨_,st _ h _ hy,_,inside _ h _ hz,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,other _ h _ hz,_,out _ h _ hy,add_comm _ _⟩
  exact ⟨disjoint_iff.mpr inf,codisjoint_iff.mpr sup⟩

end Quarter
namespace Quarter
open Module FreeJordan LowRank SongBlocks

theorem primitive_three {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hn : finrank ℚ V = 3)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (pr : ¬ LowRank.HasBlocks G) :
    Nat.card G ≤ 6 := by
  have pos : 1 ≤ (3:ℕ) := by decide
  obtain ⟨A,na,ab,c⟩ := full_centralizer pg
  obtain ⟨cyc,div⟩ := CyclotomicGap.normal_abelian (by omega) G ir pr A na ab
  let f := MulAut.conjNormal (H := A)
  have le : f.ker ≤ A := by
    intro x hx
    apply c
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have e : f x = 1 := MonoidHom.mem_ker.mp hx
    have h : x*a*x⁻¹ = a := congrArg (fun t : MulAut A => (t ⟨a,ha⟩).val) e
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have idx := (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le le)).trans (Short.aut_index A)
  rw [hn] at div
  have h := Nat.le_of_dvd pos div
  rw [← A.card_mul_index]
  have hi := idx.trans h
  suffices s : Nat.card A ≤ 2 from (Nat.mul_le_mul s hi)
  obtain ⟨k,hk⟩ := (pg.to_subgroup A).exists_card_eq
  rw [hk] at div h ⊢
  cases k with
  | zero => rw [pow_zero]; omega
  | succ k =>
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 2),
      show 2-1=1 by decide,mul_one] at div
    by_cases t : k = 0
    · rw [t];decide
    have even : 2 ∣ 2^k := by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ k by omega)
    exact ((by decide : ¬ 2 ∣ 3) (even.trans div)).elim

end Quarter
end

/- PrimeDiscriminant -/
section
namespace SquareClass
open Matrix
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem skew_diag {A : Matrix ι ι ℚ} (skew : Aᵀ = -A) (i : ι) : A i i = 0 := by
  have eq : A i i = - A i i := congrArg (fun M : Matrix ι ι ℚ => M i i) skew
  linarith

theorem skew_step (A : Matrix (Fin 2) (Fin 2) ℚ)
    (B : Matrix (Fin 2) ι ℚ) (C : Matrix ι (Fin 2) ℚ) (D : Matrix ι ι ℚ)
    (s : Aᵀ = -A) (t : Cᵀ = -B) (u : Dᵀ = -D) (nz : A 0 1 ≠ 0)
    (ih : ∀ M : Matrix ι ι ℚ, Mᵀ = -M → IsSquare M.det) :
    IsSquare (fromBlocks A B C D).det := by
  have b : Bᵀ = -C := by rw [← neg_eq_iff_eq_neg.mpr t,transpose_neg,transpose_transpose]
  have e : A 1 0 = -A 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) s
  have val : A.det = A 0 1 * A 0 1 := by
    rw [det_fin_two,skew_diag s,e]
    ring
  have unit : IsUnit A := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [val];exact mul_ne_zero nz nz))
  let : Invertible A := unit.invertible
  have inv : (⅟A)ᵀ = -⅟A := by
    have h : (⅟A)ᵀ * Aᵀ = 1 := by rw [← transpose_mul,mul_invOf_self,transpose_one]
    rw [s,mul_neg,neg_eq_iff_eq_neg] at h
    calc
      _ = (⅟A)ᵀ * A * ⅟A := by rw [mul_assoc,mul_invOf_self,mul_one]
      _ = _ := by rw [h,neg_mul,one_mul]
  rw [det_fromBlocks₁₁]
  refine IsSquare.mul ⟨_,val⟩ (ih _ ?_)
  rw [transpose_sub,transpose_mul,transpose_mul,t,b,u,inv,
    Matrix.neg_mul (⅟A),Matrix.mul_neg (⅟A),neg_neg,Matrix.neg_mul C,← Matrix.mul_assoc]
  abel

end SquareClass
namespace SquareClass
open Matrix
open scoped Matrix

theorem pair_equiv {n : ℕ} {i j : Fin (2+n)} (ne : i ≠ j) :
    ∃ e : Fin 2 ⊕ Fin n ≃ Fin (2+n), e (Sum.inl 0) = i ∧ e (Sum.inl 1) = j := by
  let f := (finSumFinEquiv (m:=2) (n:=n))
  let u : Fin 2 ⊕ Fin n := Sum.inl 0
  let v : Fin 2 ⊕ Fin n := Sum.inl 1
  let g := f.trans (Equiv.swap (f u) i)
  have eq : g u = i := Equiv.swap_apply_left (f u) i
  have off : g u ≠ g v := g.injective.ne (by simp [u,v])
  refine ⟨g.trans (Equiv.swap (g v) j),?_,?_⟩
  · change Equiv.swap (g v) j (g u) = i
    rw [Equiv.swap_apply_of_ne_of_ne off (fun q => ne (eq.symm.trans q)),eq]
  exact Equiv.swap_apply_left (g v) j

theorem skew_det (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (h : Mᵀ = -M) :
    IsSquare M.det := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : M = 0
    · subst M
      cases n with
      | zero => exact ⟨1,by simp⟩
      | succ n => exact ⟨0,by simp⟩
    obtain ⟨i,j,nz⟩ : ∃ i j, M i j ≠ 0 := by
      by_contra! all
      exact z (Matrix.ext all)
    have ne : i ≠ j := by rintro rfl;exact nz (skew_diag h _)
    obtain ⟨r,rfl⟩ : ∃ r, n = 2+r := by
      refine ⟨n-2,?_⟩
      have v : i.val ≠ j.val := fun e => ne (Fin.ext e)
      omega
    obtain ⟨e,a,b⟩ := pair_equiv ne
    let T := M.submatrix e e
    have hs : Tᵀ = -T := by unfold T;rw [transpose_submatrix,h];rfl
    have ht (i j) : T j i = -T i j := congrArg
      (fun A : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) ℚ => A i j) hs
    rw [← det_submatrix_equiv_self e]
    change IsSquare T.det
    rw [← fromBlocks_toBlocks T]
    apply skew_step _ _ _ _ (Matrix.ext fun x y => ht (.inl x) (.inl y))
      (Matrix.ext fun x y => ht (.inl x) (.inr y)) (Matrix.ext fun x y => ht (.inr x) (.inr y))
      _ (ih r (by omega))
    rwa [a,b]

end SquareClass
namespace SquareClass
open Module Polynomial IsCyclotomicExtension
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem rot_pow (g : V ≃ₗ[ℚ] V) (n : ℕ) :
    g.toLinearMap^n = (g^n).toLinearMap := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,pow_succ,ih];rfl

theorem rotation {p : ℕ} [pr : Fact p.Prime] {g : V ≃ₗ[ℚ] V}
    (pow : g^p = 1) (free : ∀ v, g v = v → v = 0)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) :
    ∃ ρ : K →ₐ[ℚ] Module.End ℚ V, ρ (z - z⁻¹) = g.toLinearMap - g.symm.toLinearMap := by
  have sum : ∑ i ∈ Finset.range p, g.toLinearMap^i = 0 := by
    apply LinearMap.ext
    intro x
    apply free
    have h := mul_geom_sum g.toLinearMap p
    rw [rot_pow,pow,show (1 : V ≃ₗ[ℚ] V).toLinearMap = 1 from rfl,sub_self,sub_mul,one_mul] at h
    exact congrArg (fun t : Module.End ℚ V => t x) (sub_eq_zero.mp h)
  let b := hz.powerBasis ℚ
  have gen : b.gen = z := hz.powerBasis_gen ℚ
  have h : aeval g.toLinearMap (minpoly ℚ b.gen) = 0 := by
    rw [gen,← hz.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat pr.out.pos),cyclotomic_prime,map_sum]
    simp only [map_pow,aeval_X]
    exact sum
  let ρ := b.lift _ h
  have rz : ρ z = g.toLinearMap := gen ▸ b.lift_gen _ h
  have rinv : ρ (z⁻¹) = g.symm.toLinearMap := by
    have mul : g.toLinearMap * ρ (z⁻¹) = 1 := by
      rw [← rz,← map_mul,mul_inv_cancel₀ (hz.ne_zero pr.out.ne_zero),map_one]
    ext x
    apply g.injective
    change g (ρ (z⁻¹) x) = g (g.symm x)
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg (fun t : Module.End ℚ V => t x) mul
  exact ⟨ρ,by rw [map_sub,rz,rinv]⟩

end SquareClass
namespace SquareClass
open Module Polynomial IsCyclotomicExtension
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem root_norm {p : ℕ} [pr : Fact p.Prime] (odd : p ≠ 2)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) :
    Algebra.norm ℚ (z - z⁻¹) = (p : ℚ) := by
  have cop : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two pr.out).mpr (Ne.symm odd)
  have irr := cyclotomic.irreducible_rat pr.out.pos
  have eq : (z - z⁻¹) * z = z^2-1 := by
    rw [sub_mul,inv_mul_cancel₀ (hz.ne_zero pr.out.ne_zero),sq]
  have e := congrArg (Algebra.norm ℚ) eq
  rw [map_mul,hz.norm_eq_one odd irr,mul_one] at e
  exact e.trans ((hz.pow_of_coprime 2 cop).norm_sub_one_of_prime_ne_two' irr odd)

theorem scalar_det {K : Type} [Field K] [NumberField K] {a : K}
    (ρ : K →ₐ[ℚ] Module.End ℚ V) :
    ∃ m : ℕ, finrank ℚ V = finrank ℚ K * m ∧
      LinearMap.det (ρ a) = (Algebra.norm ℚ a)^m := by
  let : Module K V := Module.compHom V ρ.toRingHom
  have : IsScalarTower ℚ K V := by
    apply IsScalarTower.of_algebraMap_smul
    intro q x
    change ρ (algebraMap ℚ K q) x = q • x
    rw [ρ.commutes]
    rfl
  have : FiniteDimensional K V := Module.Finite.of_restrictScalars_finite ℚ K V
  refine ⟨finrank K V,(finrank_mul_finrank ℚ K V).symm,?_⟩
  have eq : ρ a = (a • (LinearMap.id : Module.End K V)).restrictScalars ℚ := by
    ext
    rfl
  rw [eq,LinearMap.det_restrictScalars,LinearMap.det_smul,LinearMap.det_id,mul_one,map_pow]

theorem prime_det {g : V ≃ₗ[ℚ] V} {p : ℕ} [pr : Fact p.Prime]
    (odd : p ≠ 2) (pow : g^p = 1) (free : ∀ v, g v = v → v = 0) :
    ∃ m : ℕ, finrank ℚ V = (p-1)*m ∧
      LinearMap.det (g.toLinearMap - g.symm.toLinearMap) = (p : ℚ)^m := by
  let j : ℕ+ := ⟨p,pr.out.pos⟩
  let K := CyclotomicField j ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension j ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have hz := zeta_spec p ℚ K
  obtain ⟨ρ,eq⟩ := rotation pow free hz
  obtain ⟨m,dim,d⟩ := scalar_det (a:=zeta p ℚ K - (zeta p ℚ K)⁻¹) ρ
  rw [IsCyclotomicExtension.Rat.finrank p K,Nat.totient_prime pr.out] at dim
  rw [eq,root_norm odd hz] at d
  exact ⟨m,dim,d⟩

end SquareClass
namespace SquareClass
open Module Shortest LinearMap
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ}

noncomputable def disc (Q : Shell G n) : ℚ :=
  (LinearMap.BilinForm.toMatrix (Module.finBasis ℚ V) Q.B).det

theorem disc_ne (Q : Shell G n) : disc Q ≠ 0 := by
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp
  exact ⟨fun x hx => Classical.byContradiction fun ne => (Q.positive x ne).ne' (hx x),
    fun x hx => Classical.byContradiction fun ne => (Q.positive x ne).ne' (hx x)⟩

theorem square_value (Q : Shell G n) (g : G) :
    IsSquare (LinearMap.det (g.val.toLinearMap - g.val.symm.toLinearMap) * disc Q) := by
  let b := Module.finBasis ℚ V
  let a := g.val.toLinearMap - g.val.symm.toLinearMap
  let M := LinearMap.BilinForm.toMatrix b (LinearMap.BilinForm.comp Q.B a LinearMap.id)
  have rel (x y : V) : Q.B (g.val.symm x) y = Q.B x (g.val y) := by
    rw [← Q.inv g (g.val.symm x) y,LinearEquiv.apply_symm_apply]
  have h : M.transpose = -M := by
    ext i j
    simp only [M,Matrix.transpose_apply,Matrix.neg_apply,LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.comp_apply,a,LinearMap.id_apply,LinearMap.sub_apply,LinearEquiv.coe_coe,
      map_sub,rel]
    rw [Q.symm (g.val (b j)),Q.symm (b j) (g.val (b i))]
    ring
  have z := skew_det _ M h
  unfold M at z
  rw [LinearMap.BilinForm.toMatrix_comp b b,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix,LinearMap.det_id,mul_one] at z
  exact z

theorem compatible [Finite G] (dim : finrank ℚ V = n) (pos : 0 < n)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (op : p ≠ 2) (oq : q ≠ 2)
    (g h : G) (pg : g^p = 1) (ph : h^q = 1)
    (fg : ∀ v, g.val v = v → v = 0) (fh : ∀ v, h.val v = v → v = 0) :
    ∃ a b : ℕ, n = (p-1)*a ∧ n = (q-1)*b ∧ IsSquare (p^a * q^b) := by
  obtain ⟨Q⟩ := exists_shell dim pos G
  obtain ⟨a,da,ea⟩ := prime_det op (show g.val^p = 1 from congrArg G.subtype pg) fg
  obtain ⟨b,db,eb⟩ := prime_det oq (show h.val^q = 1 from congrArg G.subtype ph) fh
  refine ⟨a,b,dim.symm.trans da,dim.symm.trans db,?_⟩
  have e := ((square_value Q g).mul (square_value Q h)).div (IsSquare.sq (disc Q))
  rw [ea,eb,mul_mul_mul_comm,pow_two (disc Q), mul_div_cancel_right₀ _ (mul_ne_zero (disc_ne Q) (disc_ne Q))] at e
  apply Rat.isSquare_natCast_iff.mp
  simpa only [Nat.cast_mul,Nat.cast_pow] using e

end SquareClass
end

/- SingerDivisor -/
section
namespace BinaryPlane
open Module Shortest

theorem free_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {g : V ≃ₗ[K] V} : fixed g = ⊥ ↔ ∀ v, g v = v → v = 0 := by
  constructor
  · intro e v hv
    have h : v ∈ fixed g := fixed_iff.mpr hv
    rwa [e,Submodule.mem_bot] at h
  intro h
  exact eq_bot_iff.mpr (fun v hv => h v (fixed_iff.mp hv))

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ}
end BinaryPlane
end

/- CoupledTurn -/
section
namespace Shortest.Shell
open Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

theorem coupled_span {g k : G} {x : V} (hx : x ∈ moved k.val) (nx : x ≠ 0)
    (hy : g.val x ∈ moved k.val)
    (ang : Q.B x (g.val x) = 0)
    (dim : finrank ℚ (moved k.val) ≤ 2) :
    moved k.val = Submodule.span ℚ ({x,g.val x} : Set V) := by
  have off : g.val x ∉ ℚ ∙ x := by
    intro bad
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp bad
    have pos := Q.positive x nx
    rw [← ha,map_smul,smul_eq_mul] at ang
    have half : a = 0 := (mul_eq_zero.mp ang).resolve_right pos.ne'
    have sy := Q.inv g x x
    rw [← ha,half] at sy
    simp at sy
    exact pos.ne sy
  have le : Submodule.span ℚ ({x,g.val x} : Set V) ≤ moved k.val := by
    apply Submodule.span_le.mpr
    rintro y (rfl|h)
    · exact hx
    rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ hy
  have lt : ℚ ∙ x < Submodule.span ℚ ({x,g.val x} : Set V) := by
    constructor
    · apply Submodule.span_mono
      exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    intro l
    exact off (l (Submodule.subset_span (by simp)))
  have d := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton nx] at d
  exact (Submodule.eq_of_le_of_finrank_le le (by omega)).symm

theorem coupled_integral (k g : G)
    (neg : ∀ x ∈ moved k.val, k.val x = -x)
    (keep : ∀ x ∈ moved k.val, g.val x ∈ moved k.val)
    (rot : ∀ x ∈ moved k.val, g.val (g.val x) = -x)
    (dim : finrank ℚ (moved k.val) ≤ 2)
    (ne : ∃ v ∈ moved k.val, v ∈ Q.L ∧ v ≠ 0) :
    ∃ x ∈ Q.L, x ≠ 0 ∧ ∀ w ∈ Q.L, ∃ m : ℤ, 2 * Q.B x w = m * Q.B x x := by
  obtain ⟨x,hx,lx,nx,sh⟩ := Q.plane_minimum _ ne
  have ang := (Q.square_geometry (rot _ hx)).1
  have span := Q.coupled_span hx nx (keep _ hx) ang dim
  refine ⟨x,lx,nx,?_⟩
  intro w hw
  have l := Q.L.sub_mem hw (Q.stable k _ hw)
  obtain ⟨a,b,e⟩ := Q.square_pair lx (Q.stable g _ lx) sh span (Q.inv g x x) ang
    (moved_mem _ w) l
  refine ⟨a,?_⟩
  have eq := Q.inv k x w
  rw [neg _ hx,map_neg,LinearMap.neg_apply] at eq
  have t := congrArg (Q.B x) e
  simp only [map_add,map_sub,map_smul,smul_eq_mul,ang] at t
  linarith

end Shortest.Shell
namespace Coupled
open Module Shortest PrimeMotion
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)}

def Avoid (G : Subgroup (V ≃ₗ[ℚ] V)) : Prop :=
  ∀ k ∈ G, ∀ g ∈ G, (∀ x ∈ moved k, k x = -x) →
    (∀ x ∈ moved k, g x ∈ moved k) → (∀ x ∈ moved k, g (g x) = -x) →
    finrank ℚ (moved k) ≤ 2 → k = 1

theorem avoid [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤) :
    Avoid G := by
  intro k hk g hg neg keep rot dim
  by_contra nk
  have : Nontrivial V := by
    by_contra! h
    exact nk (LinearEquiv.ext fun _ => Subsingleton.elim _ _)
  obtain ⟨Q⟩ := exists_shell rfl (finrank_pos_iff.mpr this) G
  obtain ⟨y,hy,ny⟩ := moving_point Q ir ⟨k,hk⟩ (fun e => nk (congrArg Subtype.val e))
  have eq := full_symmetries G mx ir Q.finite ⟨y,hy,Q.ne hy⟩ (fun h _ => Q.act h)
  obtain ⟨x,lx,nx,hx⟩ := Q.coupled_integral ⟨k,hk⟩ ⟨g,hg⟩ neg keep rot dim
    ⟨_,moved_mem _ y,Q.L.sub_mem hy.1 (Q.stable ⟨k,hk⟩ y hy.1),sub_ne_zero.mpr ny⟩
  exact Q.no_root det eq lx nx hx

end Coupled
end

/- EightDivisor -/
section
namespace Coupled
open Module FreeJordan Shortest

theorem rat_two {a : ℚ} {k : ℕ} (p : a^(2^k) = 1) : a = 1 ∨ a = -1 := by
  induction k generalizing a with
  | zero => left; simpa using p
  | succ k ih =>
    rw [pow_succ',pow_mul] at p
    rcases ih p with e|e
    · exact sq_eq_one_iff.mp e
    nlinarith [sq_nonneg a]

theorem units_card (H : Subgroup ℚˣ) [Finite H] (pg : IsPGroup 2 H) : Nat.card H ∣ 2 := by
  have dich (x : H) : x.val.val = 1 ∨ x.val.val = -1 := by
    obtain ⟨k,e⟩ := pg x
    apply rat_two (k:=k)
    simpa using congrArg (fun y : H => y.val.val) e
  let f : H → Fin 2 := fun x => if x.val.val = 1 then 0 else 1
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply Units.ext
    unfold f at eq
    split_ifs at eq with hx hy hy
    · exact hx.trans hy.symm
    · contradiction
    · contradiction
    exact ((dich x).resolve_left hx).trans ((dich y).resolve_left hy).symm
  have u := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin] at u
  have l : 0 < Nat.card H := Nat.card_pos
  interval_cases (Nat.card H) <;> decide

end Coupled
end

/- MotionTrace -/
section
namespace TraceGap
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)}

theorem orbit_average (g : G) {N : ℕ} (pos : 0 < N) (pow : g^N = 1) :
    (∑ i ∈ Finset.range N, trQ (g^i)) = (N : ℚ) * finrank ℚ (fixed g.val) := by
  let F : V →ₗ[ℚ] V := ∑ i ∈ Finset.range N, (g^i).val.toLinearMap
  have inv : ∀ x, F x ∈ fixed g.val := by
    intro x
    apply fixed_iff.mpr
    unfold F
    rw [LinearMap.sum_apply,map_sum]
    have e := (Finset.sum_range_succ' (fun i => (g^i).val x) N).symm.trans
      (Finset.sum_range_succ _ _)
    rw [pow,pow_zero] at e
    exact (show ∑ i ∈ Finset.range N, g.val ((g^i).val x) = ∑ i ∈ Finset.range N, (g^i).val x by
      simpa only [pow_succ',Subgroup.coe_mul,LinearEquiv.mul_apply,add_left_inj] using e)
  have nz : (N:ℚ) ≠ 0 := by positivity
  have fix : LinearMap.IsProj (fixed g.val) ((N:ℚ)⁻¹ • F) := by
    refine ⟨fun x => (fixed g.val).smul_mem _ (inv x),?_⟩
    intro x hx
    have a : F x = (N:ℚ) • x := by
      unfold F
      rw [LinearMap.sum_apply]
      simp only [LinearEquiv.coe_coe,Subgroup.coe_pow,PrimeMotion.fixed_pow hx,
        Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]
    rw [LinearMap.smul_apply,a,inv_smul_smul₀ nz]
  have t := fix.trace
  rw [map_smul,smul_eq_mul] at t
  rw [← t,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
  exact (map_sum (LinearMap.trace ℚ V) (fun i => (g^i).val.toLinearMap) _).symm

end TraceGap
namespace TraceGap
open Module Shortest BinaryPlane

theorem chunk (f : ℕ → ℚ) (p N : ℕ) :
    (∑ i ∈ Finset.range (N*p), f i) =
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range p, f (i*p + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem coprime_trace (g : G) {N k : ℕ} (pow : g^N = 1) (co : N.Coprime k) :
    trQ (g^k) = trQ g := by
  let S := (Subgroup.zpowers g).map G.subtype
  have fS : Finite S := Finite.of_equiv _ ((Subgroup.zpowers g).equivMapOfInjective
    G.subtype G.subtype_injective).toEquiv
  let x : S := ⟨g.val,⟨g,Subgroup.mem_zpowers _,rfl⟩⟩
  have fr : Finite (extend S).range :=
    Finite.of_surjective _ (extend S).rangeRestrict_surjective
  have div : Nat.card (extend S).range ∣ N := by
    rw [← Subgroup.index_ker]
    refine (MonoidHom.ker (extend S)).index_dvd_card.trans ?_
    unfold S
    rw [Subgroup.card_map_of_injective G.subtype_injective,Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one pow
  have e := same_trace (trace_ext x) (co.of_dvd_left div)
  rw [← map_pow,trace_ext,trace_ext] at e
  exact FaithfulSMul.algebraMap_injective ℚ ℂ e

end TraceGap
namespace TraceGap
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem prime_formula (g : G) {p a : ℕ} (pr : p.Prime) (pow : g^(p^(a+1)) = 1) :
    ((p-1 : ℕ) : ℚ) * trQ g + finrank ℚ (fixed (g^p).val) =
    (p : ℚ) * finrank ℚ (fixed g.val) := by
  let N := p^a
  have pos : 0 < N := pow_pos pr.pos _
  have pow' : g^(N*p) = 1 := pow
  have pp : (g^p)^N = 1 := by rw [← pow_mul,mul_comm];exact pow'
  have h := orbit_average g (Nat.mul_pos pos pr.pos) pow'
  have b (i : ℕ) : (∑ j ∈ Finset.range p, trQ (g^(i*p+j))) =
      ((p-1 : ℕ) : ℚ) * trQ g + trQ ((g^p)^i) := by
    have e : p-1+1 = p := Nat.sub_add_cancel pr.pos
    rw [← e,Finset.sum_range_succ',e,add_zero,pow_mul']
    apply congrArg (· + trQ ((g^p)^i))
    refine Eq.trans (b := ∑ _ ∈ Finset.range (p-1), trQ g) ?_ (by simp)
    apply Finset.sum_congr rfl
    intro j hj
    refine coprime_trace g pow (Nat.Coprime.pow_left _ ?_)
    rw [add_comm,Nat.coprime_add_mul_right_right]
    exact pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega)
      (by have := Finset.mem_range.mp hj;omega))
  rw [chunk (fun k => trQ (g^k)),Nat.cast_mul] at h
  simp_rw [b] at h
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    orbit_average (g^p) pos pp,← mul_add,mul_assoc (N:ℚ) (p:ℚ)] at h
  exact mul_left_cancel₀ (by positivity : (N:ℚ) ≠ 0) h

end TraceGap
namespace TraceGap
open Module Shortest BinaryPlane FreeJordan
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n p s : ℕ}

omit [Finite G] in
theorem monotone_fixed (g : G) (k : ℕ) :
    finrank ℚ (fixed g.val) ≤ finrank ℚ (fixed (g^k).val) := by
  apply Submodule.finrank_mono
  intro x hx
  rw [Subgroup.coe_pow,fixed_iff]
  exact PrimeMotion.fixed_pow hx _

theorem trace_le_fixed (g : G) (pr : p.Prime) (h : ∃ a : ℕ, g^(p^a) = 1) :
    trQ g ≤ finrank ℚ (fixed g.val) := by
  obtain ⟨a,ha⟩ := h
  have eq := prime_formula g (a:=a) pr (by rw [pow_succ,pow_mul,ha,one_pow])
  have b := monotone_fixed g p
  have l : (0:ℚ) < ((p-1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt pr.one_lt
  apply le_of_mul_le_mul_left _ l
  rw [Nat.cast_sub pr.pos,Nat.cast_one] at eq ⊢
  have m : (finrank ℚ (fixed g.val) : ℚ) ≤ finrank ℚ (fixed (g^p).val) := by exact_mod_cast b
  linarith

omit [Finite G] in
theorem prime_motion
    (lo : ∀ g : G, g^p = 1 → g ≠ 1 → s < finrank ℚ (moved g.val))
    (g : G) (ng : g ≠ 1) {a : ℕ} (pow : g^(p^a) = 1) :
    s + finrank ℚ (fixed g.val) < finrank ℚ V := by
  induction a generalizing g with
  | zero => simp [ng] at pow
  | succ a ih =>
    by_cases e : g^p = 1
    · have d : finrank ℚ (moved g.val) + finrank ℚ (fixed g.val) = finrank ℚ V :=
        LinearMap.finrank_range_add_finrank_ker _
      exact (Nat.add_lt_add_right (lo _ e ng) _).trans_eq d
    rw [pow_succ',pow_mul] at pow
    exact lt_of_le_of_lt (Nat.add_le_add_left (monotone_fixed g p) _) (ih _ e pow)

theorem motion_gap (pr : p.Prime)
    (lo : ∀ g : G, g^p = 1 → g ≠ 1 → s < finrank ℚ (moved g.val)) :
    PrimeGap G p s := by
  rintro g ng ⟨a,h⟩
  have high := trace_le_fixed g pr ⟨a,h⟩
  rw [add_comm]
  exact lt_of_le_of_lt (add_le_add_right high _) (by exact_mod_cast prime_motion lo g ng h)

end TraceGap
end

/- PairedDivisor -/
section
namespace Paired
open Module FreeJordan Shortest Subgroup SongBlocks

def boundExp (n : ℕ) : ℕ := n + padicValNat 2 (n/2).factorial

theorem sum_boundExp (r s : ℕ) : boundExp r + boundExp s ≤ boundExp (r+s) := by
  have le : padicValNat 2 (r/2).factorial + padicValNat 2 (s/2).factorial ≤
      padicValNat 2 ((r+s)/2).factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
    rw [pow_add]
    exact (mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
        (Nat.factorial_dvd_factorial (by omega)))
  unfold boundExp
  omega

theorem double_boundExp {r : ℕ} (lo : 2 ≤ r) :
    boundExp r + boundExp r + 1 ≤ boundExp (r+r) := by
  have d : 2 * ((r/2).factorial * (r/2).factorial) ∣ r.factorial := by
    have b := block_factorial_dvd 2 (r/2) (by omega)
    have e : 2 * ((r/2).factorial * (r/2).factorial) ∣ (2*(r/2)).factorial := by
      simpa [pow_two] using b
    exact e.trans (Nat.factorial_dvd_factorial (by omega))
  have le : 1 + (padicValNat 2 (r/2).factorial + padicValNat 2 (r/2).factorial) ≤
      padicValNat 2 r.factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
    rw [pow_add,pow_one,pow_add]
    exact (Nat.mul_dvd_mul_left _ (mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd)).trans d
  unfold boundExp
  rw [show (r+r)/2=r by omega]
  omega

theorem square_boundExp {n : ℕ} (lo : 4 ≤ n) : 2*n^2 ≤ 2^boundExp n := by
  have v : 1 ≤ padicValNat 2 (n/2).factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
    rw [pow_one]
    exact Nat.prime_two.dvd_factorial.mpr (by omega)
  have b : n^2 ≤ 2^n := by
    clear v
    induction n,lo using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ 2 m]; nlinarith
  rw [boundExp,pow_add,mul_comm]
  exact Nat.mul_le_mul b (by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) v))

end Paired
namespace Paired
open Subgroup
variable {X : Type} [Group X] [Finite X]

theorem large_center (sz : Nat.card X = 8) (A : Subgroup X) (c : A ≤ center X)
    (big : 4 ≤ Nat.card A) : ∀ x y : X, x*y = y*x := by
  have small : (center X).index ≤ 2 := by
    have h := (center X).card_mul_index
    have hi := Nat.mul_le_mul_right (center X).index (big.trans (card_le_of_le c))
    omega
  have pos : 0 < (center X).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  have div : Nat.card (X ⧸ center X) ∣ 2 := by
    rw [← index_eq_card]
    interval_cases (center X).index <;> decide
  have : IsCyclic (X ⧸ center X) := isCyclic_of_card_dvd_prime div
  apply isMulCommutative_iff.mp
  exact MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' (center X))
    (by rw [QuotientGroup.ker_mk'])

theorem small_sub {A : Subgroup X} (sz : Nat.card X = 8) (big : 4 < Nat.card A) :
    A = ⊤ := by
  apply A.eq_top_of_card_eq
  have b := A.card_mul_index
  by_cases h : A.index = 1
  · rw [h,mul_one] at b
    exact b
  have lo : 2 ≤ A.index := by have : 0 < A.index := Nat.pos_of_ne_zero index_ne_zero_of_finite;omega
  have := Nat.mul_le_mul (show 5 ≤ Nat.card A by omega) lo
  omega

theorem small_product (sz : Nat.card X = 8)
    (nonab : ¬ ∀ x y : X, x*y = y*x) (A B : Subgroup X)
    (triv : ⁅A,B⁆ = ⊥) : Nat.card A * Nat.card B ≤ 16 := by
  have ba := Nat.card_le_card_of_injective _ A.subtype_injective
  have bb := Nat.card_le_card_of_injective _ B.subtype_injective
  by_cases a : 4 < Nat.card A
  · rw [small_sub sz a] at triv
    have cb : B ≤ center X := by
      intro b hb
      apply mem_center_iff.mpr
      intro x
      exact commutatorElement_eq_one_iff_mul_comm.mp
        (commutator_le.mp triv.le x (mem_top _) b hb)
    have lo : Nat.card B ≤ 2 := by
      have low : ¬ 4 ≤ Nat.card B := fun t => nonab (large_center sz B cb t)
      have dv := B.card_subgroup_dvd_card
      rw [sz] at dv
      have h : Nat.card B ≠ 3 := fun e => (by decide : ¬ 3 ∣ 8) (e ▸ dv)
      omega
    exact Nat.mul_le_mul (ba.trans_eq sz) lo
  by_cases b : 4 < Nat.card B
  · rw [small_sub sz b,commutator_comm] at triv
    have ca : A ≤ center X := by
      intro a ha
      apply mem_center_iff.mpr
      intro x
      exact commutatorElement_eq_one_iff_mul_comm.mp
        (commutator_le.mp triv.le x (mem_top _) a ha)
    have lo : Nat.card A ≤ 2 := by
      have low : ¬ 4 ≤ Nat.card A := fun t => nonab (large_center sz A ca t)
      have dv := A.card_subgroup_dvd_card
      rw [sz] at dv
      have h : Nat.card A ≠ 3 := fun e => (by decide : ¬ 3 ∣ 8) (e ▸ dv)
      omega
    exact Nat.mul_le_mul lo (bb.trans_eq sz)
  exact Nat.mul_le_mul (le_of_not_gt a) (le_of_not_gt b)

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)}

def Safe (G : Subgroup (V ≃ₗ[ℚ] V)) (A B : Subgroup G) : Prop :=
  ∀ k ∈ ⁅A,B⁆, ∀ h : G, (∀ x ∈ moved k.val, k.val x = -x) →
    (∀ x ∈ moved k.val, h.val x ∈ moved k.val) →
    (∀ x ∈ moved k.val, h.val (h.val x) = -x) →
    finrank ℚ (moved k.val) ≤ 2 → k = 1

omit [FiniteDimensional ℚ V] in
theorem reverse {A B : Subgroup G} (ok : Safe G A B) : Safe G B A := by
  unfold Safe
  rw [commutator_comm]
  exact ok

variable [Finite G]

theorem flip (dim : finrank ℚ V = 2)
  (det : ∀ g ∈ G, LinearEquiv.det g = 1) (g : G) (ne : g ≠ 1) (sq : g^2 = 1) (x : V) : g.val x = -x := by
  suffices g.val x + x = 0 by exact eq_neg_of_add_eq_zero_left this
  by_contra nz
  obtain ⟨W,d,A,f,hD,c⟩ := fixed_point G det _ nz
  rw [one_dim A hD (by omega)] at c
  have mem : g ∈ MulAction.stabilizer G (g.val x + x) := by
    change g.val (g.val x + x) = g.val x + x
    have e : g.val (g.val x) = x := congrArg (fun u : G => u.val x) sq
    rw [map_add,e,add_comm]
  rw [Subgroup.eq_bot_of_card_eq _ c] at mem
  exact ne mem

theorem get_turn (dim : finrank ℚ V = 2) (sz : Nat.card G = 4)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    ∃ h : G, ∀ y, h.val (h.val y) = -y := by
  classical
  by_cases iv : ∀ g : G, g^2 = 1
  · have inj : Function.Injective (fun g : G => decide (g = 1)) := by
      intro g h he
      have iff : g = 1 ↔ h = 1 := by simpa using he
      by_cases ng : g = 1
      · exact ng.trans (iff.mp ng).symm
      apply Subtype.ext
      ext x
      rw [flip dim det g ng (iv g),flip dim det h (mt iff.mpr ng) (iv h)]
    have le := Nat.card_le_card_of_injective _ inj
    rw [show Nat.card Bool = 2 by simp,sz] at le
    omega
  push Not at iv
  obtain ⟨g,ng⟩ := iv
  have q : (g^2)^2 = 1 := by
    rw [← pow_mul,show 2*2 = Nat.card G from sz.symm]
    exact pow_card_eq_one'
  refine ⟨g,fun y => ?_⟩
  exact flip dim det _ ng q y

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem plane_comm (dim : finrank ℚ V = 2) (sz : Nat.card G = 8) (pg : IsPGroup 2 G)
    {A B : Subgroup G} (ok : Safe G A B) : ⁅A,B⁆ = ⊥ := by
  let f := LinearEquiv.det.comp G.subtype
  let J := f.ker.map G.subtype
  have fj : Finite J := Finite.of_equiv f.ker
    (f.ker.equivMapOfInjective G.subtype G.subtype_injective).toEquiv
  have pj := (pg.to_subgroup f.ker).map G.subtype
  have dj : ∀ x ∈ J, LinearEquiv.det x = 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact MonoidHom.mem_ker.mp hx
  have fr : Finite f.range := (Set.finite_range f).to_subtype
  have um := Coupled.units_card f.range (pg.of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  have hi : Nat.card J < 8 := by
    have le := sl_odd_or_two dim (by decide) J pj dj (Or.inr rfl)
    rw [show 2^(2+padicValNat 2 (Nat.factorial 2)) = 8 by decide +kernel] at le
    exact le
  have cj : Nat.card J = 4 := by
    have d : Nat.card G ∣ 2 * Nat.card J := by
      unfold J
      rw [card_map_of_injective G.subtype_injective,← f.ker.index_mul_card,Subgroup.index_ker]
      exact Nat.mul_dvd_mul_right um _
    rw [sz] at d
    have pos : 0 < Nat.card J := Nat.card_pos
    omega
  obtain ⟨h,turn⟩ := get_turn dim cj dj
  let y : G := ⟨h.val,map_subtype_le f.ker h.property⟩
  by_contra nt
  let C := ⁅A,B⁆
  have dv := (pg.to_subgroup C).card_eq_or_dvd.resolve_left (fun e => nt (card_eq_one.mp e))
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' 2 dv
  have ne : c.val ≠ 1 := by
    intro e
    rw [show c = 1 from Subtype.ext e,orderOf_one] at hc
    omega
  have der : c.val ∈ _root_.commutator G :=
    commutator_mono (le_top (a:=A)) (le_top (a:=B)) c.property
  let k : J := ⟨c.val.val,⟨c.val,Abelianization.commutator_subset_ker f der,rfl⟩⟩
  have nk : k ≠ 1 := fun e => ne (Subtype.ext (congrArg (fun t : J => t.val) e))
  have kc : k^2 = 1 := by
    have e : c^2 = 1 := by rw [← hc,pow_orderOf_eq_one]
    exact Subtype.ext (congrArg (fun z : C => z.val.val) e)
  have neg : ∀ x, c.val.val x = -x := flip dim dj k nk kc
  apply ne
  refine ok c.val c.property y (fun x _ => neg x) ?_ (fun x _ => turn x)
    ((moved c.val.val).finrank_le.trans_eq dim)
  rintro _ ⟨x,rfl⟩
  change y.val (x-c.val.val x) ∈ moved c.val.val
  rw [map_sub,neg,map_neg,← neg (y.val x)]
  exact moved_mem _ _

end Paired
namespace Paired
open Subgroup
variable {X Y Z : Type} [Group X] [Group Y] [Group Z]

theorem card_inter [Finite X] (A K : Subgroup X) :
    Nat.card A ≤ K.index * Nat.card (A ⊓ K : Subgroup X) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero
    (show A.index ≠ 0 from index_ne_zero_of_finite))
  rw [A.index_mul_card,← mul_assoc]
  have h := Nat.mul_le_mul_right (Nat.card (A ⊓ K : Subgroup X))
    (index_inf_le (H:=A) (K:=K))
  rw [index_mul_card] at h
  exact h

theorem card_project (A : Subgroup X) (f : X →* Y) :
    Nat.card A = Nat.card (A.map f) * Nat.card (A ⊓ f.ker : Subgroup X) := by
  have eq := (f.comp A.subtype).ker.index_mul_card
  rw [index_ker,MonoidHom.range_comp,A.range_subtype] at eq
  have h : (f.comp A.subtype).ker.map A.subtype = A ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    rintro ⟨hx,hf⟩
    exact ⟨⟨x,hx⟩,hf,rfl⟩
  rw [← h,card_map_of_injective A.subtype_injective]
  exact eq.symm

theorem projected_kernel (A : Subgroup X) (f : X →* Y) (g : X →* Z)
    (inj : ∀ a b : X, f a = f b → g a = g b → a = b) :
    Nat.card ((A ⊓ f.ker : Subgroup X).map g) = Nat.card (A ⊓ f.ker : Subgroup X) := by
  let K : Subgroup X := A ⊓ f.ker
  have e : Function.Injective (g.comp K.subtype) := by
    intro a b eq
    apply Subtype.ext
    exact inj _ _ ((MonoidHom.mem_ker.mp a.property.2).trans
      (MonoidHom.mem_ker.mp b.property.2).symm) eq
  have c : Nat.card (g.comp K.subtype).range = Nat.card K := Nat.card_range_of_injective e
  rw [MonoidHom.range_comp,K.range_subtype] at c
  exact c

theorem cross_card (A B : Subgroup X) (f : X →* Y) (g : X →* Z)
    (inj : ∀ a b : X, f a = f b → g a = g b → a = b) :
    Nat.card A * Nat.card B =
      (Nat.card (A.map f) * Nat.card ((B ⊓ g.ker : Subgroup X).map f)) *
      (Nat.card ((A ⊓ f.ker : Subgroup X).map g) * Nat.card (B.map g)) := by
  rw [projected_kernel B g f (fun a b h k => inj a b k h),projected_kernel A f g inj,
    card_project A f,card_project B g]
  ac_rfl

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {A B : Subgroup G}

theorem descend (ok : Safe G A B) {P Q : Submodule ℚ V} (compl : IsCompl P Q)
    (f : G →* (P ≃ₗ[ℚ] P)) (hf : ∀ t : G, ∀ x : P, (f t x).val = t.val x.val)
    (g : G →* (Q ≃ₗ[ℚ] Q)) (hg : ∀ t : G, ∀ x : Q, (g t x).val = t.val x.val) :
    Safe f.range (A.map f.rangeRestrict)
      ((B ⊓ g.ker : Subgroup G).map f.rangeRestrict) := by
  intro k hk h neg st sq dm
  rw [← map_commutator] at hk
  obtain ⟨a,ha,rfl⟩ := hk
  obtain ⟨b,rfl⟩ := f.rangeRestrict_surjective h
  have sub : a ∈ ⁅A,B⁆ := commutator_mono le_rfl inf_le_left ha
  have ak : a ∈ g.ker :=
    commutator_le_right A g.ker (commutator_mono le_rfl inf_le_right ha)
  have fix (x : Q) : a.val x.val = x.val := by
    rw [← hg,MonoidHom.mem_ker.mp ak]
    rfl
  have range := (Quarter.supported compl (hf a) fix).2
  change ∀ x ∈ moved (f a), (f a) x = -x at neg
  change ∀ x ∈ moved (f a), f b x ∈ moved (f a) at st
  change ∀ x ∈ moved (f a), f b (f b x) = -x at sq
  have e : a = 1 := by
    apply ok a sub b
    · rw [range]
      rintro _ ⟨x,hx,rfl⟩
      change a.val x.val = -x.val
      rw [← hf,neg _ hx]
      rfl
    · rw [range]
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,st _ hx,hf _ _⟩
    · rw [range]
      rintro _ ⟨x,hx,rfl⟩
      change b.val (b.val x.val) = -x.val
      rw [← hf,← hf,sq _ hx]
      rfl
    rw [range]
    exact (Submodule.finrank_map_le _ _).trans dm
  rw [e,map_one]

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup SongBlocks

def Bound (n : ℕ) : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    finrank ℚ V = n → 1 ≤ n →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G → IsPGroup 2 G →
    ∀ A B : Subgroup G, Safe G A B → Nat.card A * Nat.card B ≤ 2^boundExp n * 2^boundExp n

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {A B : Subgroup G}

theorem split {P Q : Submodule ℚ V} (compl : IsCompl P Q)
    (p : 1 ≤ finrank ℚ P) (q : 1 ≤ finrank ℚ Q)
    (ip : Bound (finrank ℚ P)) (iq : Bound (finrank ℚ Q))
    (pg : IsPGroup 2 G) (ok : Safe G A B)
    (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P) (hQ : ∀ g ∈ G, ∀ x ∈ Q, g x ∈ Q) :
    Nat.card A * Nat.card B ≤
      2^(boundExp (finrank ℚ P) + boundExp (finrank ℚ Q)) *
      2^(boundExp (finrank ℚ P) + boundExp (finrank ℚ Q)) := by
  obtain ⟨f,hf⟩ := restrict_group G P hP
  obtain ⟨g,hg⟩ := restrict_group G Q hQ
  have ff : Finite f.range := (Set.finite_range f).to_subtype
  have fg : Finite g.range := (Set.finite_range g).to_subtype
  have pf := pg.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have qg := pg.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  have inj : ∀ a b : G, f.rangeRestrict a = f.rangeRestrict b →
      g.rangeRestrict a = g.rangeRestrict b → a = b := by
    intro a b e d
    have u : f a = f b := congrArg Subtype.val e
    have v : g a = g b := congrArg Subtype.val d
    apply Subtype.ext
    ext x
    obtain ⟨⟨x,y⟩,rfl⟩ := (P.prodEquivOfIsCompl Q compl).surjective x
    change a.val (x.val+y.val) = b.val (x.val+y.val)
    rw [map_add,map_add,← hf,← hf,← hg,← hg,u,v]
  have x := ip P rfl p f.range ff pf _ _ (descend ok compl f hf g hg)
  have y := iq Q rfl q g.range fg qg _ _ (reverse (descend (reverse ok) compl.symm g hg f hf))
  rw [cross_card A B f.rangeRestrict g.rangeRestrict inj,
    MonoidHom.ker_rangeRestrict,MonoidHom.ker_rangeRestrict,pow_add]
  convert Nat.mul_le_mul x y using 1
  ac_rfl

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup SongBlocks

theorem direct {X : Type} [Group X] [Finite X] (A B : Subgroup X) {t : ℕ}
    (h : Nat.card X ≤ t) : Nat.card A * Nat.card B ≤ t * t :=
  Nat.mul_le_mul ((Nat.card_le_card_of_injective _ A.subtype_injective).trans h)
    ((Nat.card_le_card_of_injective _ B.subtype_injective).trans h)

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {A B : Subgroup G}

theorem degree_two (dim : finrank ℚ V = 2) (pg : IsPGroup 2 G)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (ok : Safe G A B) : Nat.card A * Nat.card B ≤ 2^boundExp 2 * 2^boundExp 2 := by
  have hi := two_induction 2 V dim (by decide) G inferInstance pg
  rw [show 2^(2+padicValNat 2 (Nat.factorial 2)) = 8 by decide +kernel] at hi
  rw [show 2^boundExp 2 = 4 by decide +kernel]
  by_cases lo : Nat.card G ≤ 4
  · exact direct _ _ lo
  have sz : Nat.card G = 8 := by
    obtain ⟨k,h⟩ := pg.exists_card_eq
    have s : k ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.ge.trans hi)
    have t : 2 < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((lt_of_not_ge lo).trans_eq h)
    rw [h,show k = 3 by omega]
    rfl
  refine small_product sz ?_ A B (plane_comm dim sz pg ok)
  intro ab
  obtain ⟨_,dv⟩ := Short.abelian_irreducible (by omega) G ab ir
  rw [dim,sz] at dv
  exact (by decide +kernel : ¬ Nat.totient 8 ∣ 2) dv

theorem primitive {n : ℕ} (dim : finrank ℚ V = n) (lo : 3 ≤ n)
    (pg : IsPGroup 2 G)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (pr : ¬ LowRank.HasBlocks G) : Nat.card G ≤ 2^boundExp n := by
  by_cases e : n = 3
  · subst e
    exact (Quarter.primitive_three dim G pg ir pr).trans (by decide +kernel)
  have b := two_primitive_square dim (by omega) G pg ir pr
  apply le_trans _ (square_boundExp (by omega))
  nlinarith

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V]
    {G H : Subgroup (V ≃ₗ[ℚ] V)} {A B : Subgroup G}

theorem restrict_pair (le : H ≤ G) (ok : Safe G A B) :
    Safe H (A.comap (inclusion le)) (B.comap (inclusion le)) := by
  intro k hk h n s q d
  have sub : (⁅A.comap (inclusion le),B.comap (inclusion le)⁆ : Subgroup H).map
      (inclusion le) ≤ ⁅A,B⁆ := by
    rw [map_commutator]
    exact commutator_mono (map_comap_le _ _) (map_comap_le _ _)
  exact Subtype.ext (congrArg (fun z : G => z.val) (ok _ (sub ⟨_,hk,rfl⟩) (inclusion le h) n s q d))

theorem restrict_card [Finite G] (K : Subgroup G) (A : Subgroup G) :
    Nat.card A ≤ K.index *
      Nat.card (A.comap (inclusion (map_subtype_le K))) := by
  have le := map_subtype_le K
  have e : (A.comap (inclusion le)).map (inclusion le) = A ⊓ K := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨hu,?_⟩
      obtain ⟨v,hv,ev⟩ := u.property
      have h : v = inclusion le u := Subtype.ext ev
      exact h ▸ hv
    rintro ⟨ha,hk⟩
    exact ⟨⟨x.val,⟨x,hk,rfl⟩⟩,ha,rfl⟩
  have h := card_inter A K
  rw [← e,card_map_of_injective (inclusion_injective le)] at h
  exact h

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup SongBlocks
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {A B : Subgroup G}

theorem half_step {n : ℕ} (hi : 3 ≤ n) (dim : finrank ℚ V = n)
    (ih : ∀ m, m < n → Bound m) (pg : IsPGroup 2 G) (ok : Safe G A B)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (im : LowRank.HasBlocks G) : Nat.card A * Nat.card B ≤ 2^boundExp n * 2^boundExp n := by
  obtain ⟨K,idx,U,nb,nt,st⟩ := Quarter.reducible_half pg ir im
  obtain ⟨W,comp,same,sw⟩ := Quarter.split_half K idx ir U nb nt st
  have eq := (Submodule.finrank_add_eq_of_isCompl comp).trans dim
  let H := K.map G.subtype
  have f : Finite H := Finite.of_equiv K (K.equivMapOfInjective _ G.subtype_injective).toEquiv
  have sub : H ≤ G := Subgroup.map_subtype_le K
  have ph := (pg.to_subgroup K).map G.subtype
  have b := split comp (by omega) (by omega) (ih _ (by omega)) (ih _ (by omega))
    ph (restrict_pair sub ok)
    (by rintro _ ⟨g,hg,rfl⟩;exact st g hg)
    (by rintro _ ⟨g,hg,rfl⟩;exact sw g hg)
  rw [same] at b eq
  apply (Nat.mul_le_mul (restrict_card K A) (restrict_card K B)).trans
  rw [mul_mul_mul_comm,idx]
  apply (Nat.mul_le_mul_left (2*2) b).trans
  rw [mul_mul_mul_comm]
  have ar : boundExp (finrank ℚ U) + boundExp (finrank ℚ U) + 1 ≤ boundExp n :=
    (double_boundExp (by omega)).trans_eq (congrArg boundExp eq)
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) ar
  rw [pow_succ'] at v
  exact Nat.mul_le_mul v v

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup SongBlocks

theorem induction (n : ℕ) : Bound n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ dim pos G fg pg A B ok
    by_cases e : n = 1
    · subst e
      apply direct
      have h := two_induction 1 V dim pos G fg pg
      rw [show (1 + padicValNat 2 (Nat.factorial 1)) = boundExp 1 by decide +kernel] at h
      exact h
    by_cases red : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤
    · by_cases t : n = 2
      · subst t
        exact degree_two dim pg red ok
      by_cases im : LowRank.HasBlocks G
      · exact half_step (by omega) dim ih pg ok red im
      exact direct _ _ (primitive dim (by omega) pg red im)
    push Not at red
    obtain ⟨P,hP,ne,nt⟩ := red
    obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
    have lo := Submodule.one_le_finrank_iff.mpr ne
    have lt := Submodule.finrank_lt nt
    have eq := (Submodule.finrank_add_eq_of_isCompl hq).trans dim
    have b := split hq lo (by omega) (ih _ (by omega)) (ih _ (by omega)) pg ok hP hQ
    have a := Nat.pow_le_pow_right (by decide : 0 < 2)
      ((sum_boundExp _ _).trans_eq (congrArg boundExp eq))
    exact b.trans (Nat.mul_le_mul a a)

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

theorem two_bound (dim : finrank ℚ V = n) (pos : 1 ≤ n)
    (pg : IsPGroup 2 G) (no : Coupled.Avoid G) : Nat.card G ≤ 2^boundExp n := by
  have ok : Safe G ⊤ ⊤ := by
    intro k _ h neg st sq d
    exact Subtype.ext (no _ k.property _ h.property neg st sq d)
  have b := induction n V dim pos G inferInstance pg ⊤ ⊤ ok
  rw [card_top] at b
  by_contra! lt
  exact b.not_gt (mul_self_lt_mul_self (Nat.zero_le _) lt)

theorem two_part (dim : finrank ℚ V = n) (pos : 1 ≤ n) (no : Coupled.Avoid G) :
    (Nat.card G).factorization 2 ≤ boundExp n := by
  let P : Sylow 2 G := Classical.arbitrary _
  let S := P.toSubgroup
  let H := S.map G.subtype
  have fs : Finite H := Finite.of_equiv S (S.equivMapOfInjective G.subtype G.subtype_injective).toEquiv
  have co : Coupled.Avoid H := fun k hk g hg =>
    no _ (Subgroup.map_subtype_le S hk) _ (Subgroup.map_subtype_le S hg)
  have b := two_bound dim pos (P.isPGroup'.map G.subtype) co
  rw [show Nat.card H = Nat.card S from Subgroup.card_map_of_injective G.subtype_injective,
    show Nat.card S = 2^(Nat.card G).factorization 2 from P.card_eq_multiplicity] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

end Paired
namespace Paired
open Module Shortest PrimeMotion FreeJordan
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

omit [Finite G] in
theorem third_gap (g : G) (pow : g^3 = 1)
    (hi : 2 < finrank ℚ (moved g.val)) : 3 < finrank ℚ (moved g.val) := by
  by_contra! lo
  let K := CyclotomicField 3 ℚ
  have : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K
  have : Nontrivial (moved g.val) := finrank_pos_iff.mp (by omega : 0 < finrank ℚ (moved g.val))
  obtain ⟨ρ,_⟩ := field_representation (show g.val^3 = 1 from congrArg G.subtype pow)
    (IsCyclotomicExtension.zeta_spec 3 ℚ K)
  have d : finrank ℚ K = 2 := (IsCyclotomicExtension.Rat.finrank 3 K).trans (by decide +kernel)
  have a := single_copy ρ (by omega)
  omega

theorem extra_two (n : ℕ) : n/2 + boundExp n = mu n 2 := by
  have e := TraceGap.factorial_step n Nat.prime_two
  rw [Nat.factorization_def _ Nat.prime_two,Nat.factorization_def _ Nat.prime_two] at e
  simp only [boundExp,mu,show 2-1 = 1 by rfl,Nat.div_one]
  omega

end Paired
end

/- TraceEndpoints -/
section
namespace TraceGap
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n s p k a : ℕ}

theorem strict_lower (dim : finrank ℚ V = n) (pr : p.Prime)
    (div : n = (p-1)*k)
    (no : ¬ ∃ g : G, g^p = 1 ∧ ∀ x, g.val x = x → x = 0)
    (g : G) (pow : ∃ a : ℕ, g^(p^a) = 1) : -(k:ℚ) < trQ g := by
  obtain ⟨b,hb⟩ := pow
  have eq := prime_formula g (a:=b) pr (by rw [pow_succ,pow_mul,hb,one_pow])
  have pos : (0:ℚ) < ((p-1:ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt pr.one_lt
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [mul_neg,← Nat.cast_mul,← div]
  have hi : (finrank ℚ (fixed (g^p).val) : ℚ) ≤ n := by
    exact_mod_cast (fixed (g^p).val).finrank_le.trans_eq dim
  by_cases e : fixed g.val = ⊥
  · have nt : fixed (g^p).val ≠ ⊤ := by
      intro z
      apply no
      refine ⟨g,?_,free_iff.mp e⟩
      exact Subtype.ext (LinearEquiv.ext (fun x => fixed_iff.mp (show x ∈ fixed (g^p).val by
        rw [z];exact Submodule.mem_top)))
    have lt : (finrank ℚ (fixed (g^p).val) : ℚ) < n := by
      exact_mod_cast (Submodule.finrank_lt nt).trans_eq dim
    rw [e,finrank_bot,Nat.cast_zero,mul_zero] at eq
    linarith
  have pl : 0 < (p:ℚ) * finrank ℚ (fixed g.val) :=
    mul_pos (by exact_mod_cast pr.pos)
      (by exact_mod_cast (Submodule.one_le_finrank_iff.mpr e))
  linarith

omit [Finite G] in
theorem nonzero_motion (g : G) (ne : g ≠ 1) : 0 < finrank ℚ (moved g.val) := by
  apply Submodule.one_le_finrank_iff.mpr
  intro e
  apply ne
  apply Subtype.ext
  ext x
  have m := moved_mem g.val x
  rw [e,Submodule.mem_bot] at m
  exact (sub_eq_zero.mp m).symm

theorem zero_gap (pr : p.Prime) : PrimeGap G p 0 :=
  motion_gap pr (fun g _ ne => nonzero_motion g ne)

end TraceGap
namespace TraceGap
open Module Shortest BinaryPlane Ternary
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n s p k a : ℕ}

theorem force_free (dim : finrank ℚ V = n) (pr : p.Prime)
    (div : n = (p-1)*k) (le : s ≤ n+k-1) (gap : PrimeGap G p s)
    (test : ¬ p^a * s.factorial ∣ (n+k-1).factorial)
    (dvd : p^a ∣ Nat.card G) :
    ∃ g : G, g^p = 1 ∧ ∀ x, g.val x = x → x = 0 := by
  by_contra no
  have : Fact p.Prime := ⟨pr⟩
  let P := Classical.arbitrary (Sylow p G)
  let S := P.toSubgroup
  have d : p^a ∣ Nat.card S := by
    rw [show Nat.card S = p^(Nat.card G).factorization p from P.card_eq_multiplicity]
    apply Nat.pow_dvd_pow
    have q := (Nat.factorization_le_iff_dvd (pow_pos pr.pos _).ne'
      (Nat.card_pos (α:=G)).ne').mpr dvd p
    rwa [Nat.factorization_pow_self pr] at q
  let r : Representation ℂ S (TensorProduct ℚ ℂ V) :=
    (naturalRep (extend G).range).comp ((extend G).rangeRestrict.comp S.subtype)
  apply test
  apply (Nat.mul_dvd_mul_right d _).trans
  refine factorial_dvd (n:=n) le (Virtual.ofRep r)
    (by rw [Representation.char_one,Module.finrank_baseChange,dim]) ?_
  intro x hx
  have ne : x.val ≠ 1 := fun e => hx (Subtype.ext e)
  obtain ⟨a,ha⟩ := P.isPGroup' x
  have pp : ∃ a : ℕ, x.val^(p^a) = 1 := ⟨a,congrArg S.subtype ha⟩
  have hi := gap _ ne pp
  have lo := strict_lower dim pr div no _ pp
  obtain ⟨z,hz⟩ := int_value x.val
  rw [hz,dim] at hi
  rw [hz] at lo
  have high : z + s < (n : ℤ) := by exact_mod_cast hi
  have low : -(k:ℤ) < z := by exact_mod_cast lo
  refine ⟨((n:ℤ)-z).toNat,by omega,by omega,?_⟩
  change TraceOrbit.tr ((extend G).rangeRestrict x.val) + _ = _
  rw [trace_ext,hz,map_intCast]
  exact_mod_cast (show z + (((n:ℤ)-z).toNat : ℤ) = (n:ℤ) by omega)

end TraceGap
end

/- TwentyThreeNormalizer -/
section
namespace PrimeMotion
open Module
variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem integer_det (J : Submodule ℤ W) [Module.Finite ℤ J]
    (full : Submodule.span ℚ (J : Set W) = ⊤)
    (T : Module.End ℚ W) (F : Module.End ℤ J) (act : ∀ x : J, (F x).val = T x.val) :
    ((LinearMap.det F : ℤ) : ℚ) = LinearMap.det T := by
  classical
  have : Module.IsTorsionFree ℤ W := Module.IsTorsionFree.trans ℚ
  have : Module.Free ℤ J := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ J
  have li : LinearIndependent ℚ (J.subtype ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' J.subtype J.ker_subtype)
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (J.subtype ∘ b)) := by
    rw [← full]
    apply Submodule.span_le.mpr
    intro x hx
    have h : (⟨x,hx⟩ : J) ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq];exact Submodule.mem_top
    have m : x ∈ (Submodule.span ℤ (Set.range b)).map J.subtype := ⟨_,h,rfl⟩
    rw [Submodule.map_span,← Set.range_comp] at m
    exact Submodule.span_le_restrictScalars ℤ ℚ _ m
  let B := Basis.mk li sp
  have co (i) : B i = (b i).val := Basis.mk_apply li sp i
  have rep (x : J) (i) : B.repr x.val i = (b.repr x i : ℚ) := by
    have h : x.val = ∑ j, b.repr x j • B j := by
      simp_rw [co]
      exact (congrArg J.subtype (b.sum_repr x)).symm.trans (by rw [map_sum];simp)
    rw [h,map_sum,Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [← LinearMap.det_toMatrix b,← LinearMap.det_toMatrix B]
  change (Int.castRingHom ℚ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply,co,← act,rep]
  rfl

theorem lattice_index (J : Submodule ℤ W) [Module.Finite ℤ J]
    (full : Submodule.span ℚ (J : Set W) = ⊤)
    (T : Module.End ℚ W) (F : Module.End ℤ J) (act : ∀ x : J, (F x).val = T x.val)
    (inj : Function.Injective T) {p : ℕ} (det : LinearMap.det T = (p : ℚ)) :
    Nat.card (J ⧸ F.range) = p := by
  have : Module.IsTorsionFree ℤ W := Module.IsTorsionFree.trans ℚ
  have : Module.Free ℤ J := Module.free_of_finite_type_torsion_free'
  have fi : Function.Injective F := by
    intro x y h
    exact Subtype.ext (inj ((act x).symm.trans ((congrArg Subtype.val h).trans (act y))))
  have d : LinearMap.det F = (p : ℤ) := by
    exact_mod_cast (integer_det J full T F act).trans det
  have e := Submodule.natAbs_det_equiv F.range (LinearEquiv.ofInjective F fi)
  change (LinearMap.det F).natAbs = _ at e
  rw [← e,d,Int.natAbs_natCast]

end PrimeMotion
namespace PrimeMotion
open Module

theorem signed_generator {L : Type} [AddCommGroup L] {p : ℕ} [hp : Fact p.Prime]
    (odd : p ≠ 2) (N : Submodule ℤ L) (card : Nat.card (L ⧸ N) = p)
    (T : L →ₗ[ℤ] L) (sq : ∀ x, T (T x) = x) :
    ∃ y : L, y ≠ 0 ∧ (T y = y ∨ T y = -y) ∧
      ∀ x : L, ∃ a : ℤ, x - a • y ∈ N := by
  have : Finite (L ⧸ N) := Nat.finite_of_card_ne_zero (by rw [card];exact hp.out.ne_zero)
  have : Nontrivial (L ⧸ N) := by
    by_contra! h
    rw [Nat.card_unique] at card
    exact hp.out.ne_one card.symm
  obtain ⟨v,nv⟩ := exists_ne (0 : L ⧸ N)
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective N v
  change N.mkQ x ≠ 0 at nv
  have aux : ∃ y, N.mkQ y ≠ 0 ∧ (T y = y ∨ T y = -y) := by
    by_cases ne : N.mkQ (x + T x) ≠ 0
    · exact ⟨_,ne,Or.inl (by rw [map_add,sq,add_comm])⟩
    refine ⟨x - T x,?_,Or.inr (by rw [map_sub,sq,neg_sub])⟩
    intro h
    have e := not_ne_iff.mp ne
    rw [map_sub,sub_eq_zero] at h
    rw [map_add,← h,← two_nsmul] at e
    have d := addOrderOf_dvd_natCard (N.mkQ x)
    rw [card] at d
    have o := (Nat.dvd_prime hp.out |>.mp d).resolve_left
      (fun f => nv (by simpa only [f,one_smul] using addOrderOf_nsmul_eq_zero (N.mkQ x)))
    exact odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      (o ▸ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr e)))
  obtain ⟨y,ny,sign⟩ := aux
  refine ⟨y,fun e => ny (by rw [e,map_zero]),sign,?_⟩
  intro z
  have top := zmultiples_eq_top_of_prime_card card ny
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (show N.mkQ z ∈ AddSubgroup.zmultiples (N.mkQ y) from top.symm ▸ AddSubgroup.mem_top _)
  refine ⟨a,(Submodule.Quotient.mk_eq_zero N).mp ?_⟩
  change N.mkQ (z - a • y) = 0
  rw [map_sub,map_zsmul,ha,sub_self]

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

theorem projected
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) :
    ∃ J : Submodule ℤ (moved g.val), Module.Finite ℤ J ∧
      Submodule.span ℚ (J : Set (moved g.val)) = ⊤ ∧
      (∀ v ∈ J, step g.val v ∈ J) ∧
      (∀ x ∈ Q.S, ∃ v ∈ J, x - v.val ∈ fixed g.val) ∧
      (∀ v ∈ J, g.val v.val - v.val ∈ Q.L) ∧
      (∀ h : G, (∀ u ∈ fixed g.val, h.val u ∈ fixed g.val) →
        ∀ v ∈ J, ∀ w : moved g.val, w.val = h.val v.val → w ∈ J) := by
  obtain ⟨P,range,rest,comm⟩ := projection Q g
  let W := moved g.val
  let R := P.codRestrict W range
  let L := Submodule.span ℤ Q.S
  let J := L.map (R.restrictScalars ℤ)
  have fin : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ Q.finite
  have proj (x : V) (hx : x ∈ Q.S) : R x ∈ J := ⟨x,Submodule.subset_span hx,rfl⟩
  have uniq (x : V) (v : W) (e : x - v.val ∈ fixed g.val) : R x = v := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp (perp_disjoint Q g)
    · change P x - v.val ∈ _
      simpa using (fixed g.val).sub_mem e (rest x)
    exact W.sub_mem (R x).property v.property
  refine ⟨J,Module.Finite.map _ _,?_,?_,?_,?_,?_⟩
  · have top : Submodule.span ℚ Q.S = ⊤ := by
      have hS : G ≤ symmetries Q.S := fun _ hg => symmetry Q.finite fun _ => Q.act ⟨_,hg⟩
      rcases ir _ (span_stable G hS) with b|t
      · obtain ⟨v,hv⟩ := Q.nonempty
        have h : v ∈ Submodule.span ℚ Q.S := Submodule.subset_span hv
        rw [b,Submodule.mem_bot] at h
        exact (Q.ne hv h).elim
      exact t
    have le : Submodule.span ℚ Q.S ≤ (Submodule.span ℚ (J : Set W)).comap R :=
      Submodule.span_le.mpr (fun x hx => Submodule.subset_span (proj x hx))
    rw [top] at le
    apply top_unique
    intro v _
    have h : R v.val ∈ Submodule.span ℚ (J : Set W) := le Submodule.mem_top
    rwa [uniq v.val v (by rw [sub_self];exact Submodule.zero_mem _)] at h
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨g.val x,integral_span Q g x hx,Subtype.ext (comm x)⟩
  · exact fun x hx => ⟨R x,proj x hx,rest x⟩
  · rintro _ ⟨x,hx,rfl⟩
    have e := fixed_iff.mp (rest x)
    rw [map_sub] at e
    change g.val (P x) - P x ∈ Q.L
    have h : g.val (P x) - P x = g.val x - x := by
      calc
        _ = (g.val x - P x) - (g.val x - g.val (P x)) := by abel
        _ = _ := by rw [e];abel
    rw [h]
    exact Submodule.span_le.mpr (fun x hx => hx.1) (L.sub_mem (integral_span Q g x hx) hx)
  rintro h inv _ ⟨x,hx,rfl⟩ w eq
  refine ⟨h.val x,integral_span Q h x hx,uniq (h.val x) w ?_⟩
  rw [eq,← map_sub]
  exact inv _ (rest x)

end PrimeMotion
namespace PrimeMotion
open Module Shortest Equiv IsCyclotomicExtension NumberField

theorem rev_18 : Perm.sign (Fin.revPerm (n:=18)) = -1 := by
  have h : (Fin.revPerm (n:=18)) =
      swap 0 17 * swap 1 16 * swap 2 15 * swap 3 14 * swap 4 13 * swap 5 12 * swap 6 11 * swap 7 10 * swap 8 9 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  rw [h,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,
    Perm.sign_swap (by decide : (0:Fin 18) ≠ 17),
    Perm.sign_swap (by decide : (1:Fin 18) ≠ 16),
    Perm.sign_swap (by decide : (2:Fin 18) ≠ 15),
    Perm.sign_swap (by decide : (3:Fin 18) ≠ 14),
    Perm.sign_swap (by decide : (4:Fin 18) ≠ 13),
    Perm.sign_swap (by decide : (5:Fin 18) ≠ 12),
    Perm.sign_swap (by decide : (6:Fin 18) ≠ 11),
    Perm.sign_swap (by decide : (7:Fin 18) ≠ 10),
    Perm.sign_swap (by decide : (8:Fin 18) ≠ 9)]
  simp

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {p : ℕ} [pr : Fact p.Prime]

theorem orbit_basis {a : V ≃ₗ[ℚ] V} (pow : a^p = 1) (dim : finrank ℚ (moved a) = p-1)
    (y : moved a) (ny : y ≠ 0) :
    ∃ (d : ℕ) (b : Basis (Fin d) ℚ (moved a)),
      d+1 = p ∧ ∀ i, (b i).val = (a^(i.val+1)) y.val := by
  let j : ℕ+ := ⟨p,pr.out.pos⟩
  let K := CyclotomicField j ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension j ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have hz := zeta_spec p ℚ K
  have : Nontrivial (moved a) := ⟨y,0,ny⟩
  obtain ⟨ρ,eq⟩ := field_representation pow hz
  have size : finrank ℚ K = p-1 :=
    (IsCyclotomicExtension.Rat.finrank p K).trans (Nat.totient_prime pr.out)
  obtain ⟨f,hf⟩ := identify ρ (by have := pr.out.two_le;omega)
  obtain ⟨t,rfl⟩ := f.surjective y
  have nt : t ≠ 0 := fun e => ny (by rw [e,map_zero])
  exact coordinate_basis hz f (fun b => by rw [hf,eq];rfl) nt

omit [FiniteDimensional ℚ V] in
theorem reflects {a : V ≃ₗ[ℚ] V} {d : ℕ}
    (pow : a^(d+1) = 1) (A : Module.End ℚ (moved a)) (y : moved a)
    (fix : A y = y) (anti : ∀ v, step a (A (step a v)) = A v)
    (b : Basis (Fin d) ℚ (moved a)) (label : ∀ i, (b i).val = (a^(i.val+1)) y.val) :
    (mirror b).toLinearMap = A := by
  have act (k : ℕ) (v : moved a) : (a^k) (A ((step a^k) v)).val = (A v).val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ,pow_succ']
      change (a^k) (step a (A (step a ((step a^k) v)))).val = (A v).val
      rw [anti,ih]
  apply b.ext
  intro i
  change mirror b (b i) = A (b i)
  rw [mirrored]
  apply Subtype.ext
  apply (a^(i.val+1)).injective
  have h : b i = (step a^(i.val+1)) y :=
    Subtype.ext ((label i).trans (step_pow _ _ _).symm)
  rw [label,h,act,fix]
  change (a^(i.val+1) * a^(i.rev.val+1)) y.val = _
  rw [← pow_add,Fin.val_rev,show i.val+1+(d-(i.val+1)+1) = d+1 by omega,pow]
  rfl

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane IsCyclotomicExtension NumberField Polynomial
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n p : ℕ} [pr : Fact p.Prime]

theorem difference_det {a : V ≃ₗ[ℚ] V} (odd : p ≠ 2) (pow : a^p = 1)
    (dim : finrank ℚ (moved a) = p-1) :
    LinearMap.det (step a - 1) = (p : ℚ) := by
  let j : ℕ+ := ⟨p,pr.out.pos⟩
  let K := CyclotomicField j ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension j ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have hz := zeta_spec p ℚ K
  obtain ⟨ρ,eq⟩ := field_representation pow hz
  obtain ⟨m,d,t⟩ := SquareClass.scalar_det (a:=zeta p ℚ K - 1) ρ
  rw [IsCyclotomicExtension.Rat.finrank p K,Nat.totient_prime pr.out,dim] at d
  have pos : 0 < p-1 := by have := pr.out.two_le;omega
  have e : m = 1 := Nat.eq_of_mul_eq_mul_left pos (by rw [mul_one,d.symm])
  rw [map_sub,eq,map_one,hz.norm_sub_one_of_prime_ne_two'
    (cyclotomic.irreducible_rat pr.out.pos) odd,e,pow_one] at t
  exact t

include pr in
theorem orient (Q : Shell G n) (g : G) (odd : p ≠ 2) (pow : g.val^p = 1)
    (dim : finrank ℚ (moved g.val) = p-1)
    (J : Submodule ℤ (moved g.val)) [Module.Finite ℤ J]
    (full : Submodule.span ℚ (J : Set (moved g.val)) = ⊤)
    (stable : ∀ v ∈ J, step g.val v ∈ J)
    (T : Module.End ℚ (moved g.val)) (sq : ∀ x, T (T x) = x)
    (act : ∀ v ∈ J, T v ∈ J)
    (anti : ∀ v, step g.val (T (step g.val v)) = T v) :
    ∃ (A : Module.End ℚ (moved g.val)) (y : moved g.val), y ≠ 0 ∧ A y = y ∧
      (∀ v, step g.val (A (step g.val v)) = A v) ∧
      ∀ x ∈ J, ∃ v ∈ J, A x - x = step g.val v - v := by
  let R := step g.val
  let D : Module.End ℚ (moved g.val) := R - 1
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro x hx
    have e : R x = x := sub_eq_zero.mp hx
    exact Subtype.ext (Submodule.disjoint_def.mp (perp_disjoint Q g) x.val
      (fixed_iff.mpr (congrArg Subtype.val e)) x.property)
  let F := (D.restrictScalars ℤ).restrict (p:=J) (fun x hx => J.sub_mem (stable x hx) hx)
  let B := (T.restrictScalars ℤ).restrict act
  have card := lattice_index J full D F (fun x => rfl) inj (difference_det odd pow dim)
  obtain ⟨y,ny,sg,gen⟩ := signed_generator odd F.range card B
    (fun x => Subtype.ext (sq x.val))
  have choose : ∃ A : Module.End ℚ (moved g.val), A y.val = y.val ∧
      (∀ v ∈ J, A v ∈ J) ∧ ∀ v, R (A (R v)) = A v := by
    rcases sg with pos|neg
    · exact ⟨T,congrArg Subtype.val pos,act,anti⟩
    refine ⟨-T,?_,fun v hv => J.neg_mem (act _ hv),?_⟩
    · change -(T y.val) = _
      rw [show T y.val = -y.val from congrArg Subtype.val neg,neg_neg]
    intro v
    change step g.val (-(T (step g.val v))) = -(T v)
    rw [map_neg,anti]
  obtain ⟨A,fix,pres,rev⟩ := choose
  refine ⟨A,y.val,fun h => ny (Subtype.ext h),fix,rev,?_⟩
  intro x hx
  obtain ⟨i,z,hz⟩ := gen ⟨x,hx⟩
  have eq : R z.val - z.val = x - i • y.val := congrArg Subtype.val hz
  refine ⟨-(A (R z.val)) - z.val,J.sub_mem (J.neg_mem
    (pres _ (stable _ z.property))) z.property,?_⟩
  have e : x = R z.val - z.val + i • y.val := (sub_eq_iff_eq_add.mp eq.symm)
  change A x - x = R _ - _
  rw [e,map_add,map_zsmul,fix,map_sub,map_sub,map_neg,rev]
  abel

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n p : ℕ} [pr : Fact p.Prime]

theorem no_reversing (Q : Shell G n) (g : G) (odd : p ≠ 2) (pow : g.val^p = 1)
    (dim : finrank ℚ (moved g.val) = p-1)
    (neg : ∀ d : ℕ, d+1 = p → Equiv.Perm.sign (Fin.revPerm (n:=d)) = -1)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (J : Submodule ℤ (moved g.val)) [Module.Finite ℤ J]
    (full : Submodule.span ℚ (J : Set (moved g.val)) = ⊤)
    (stable : ∀ v ∈ J, step g.val v ∈ J)
    (proj : ∀ x ∈ Q.S, ∃ v ∈ J, x - v.val ∈ fixed g.val)
    (lift : ∀ v ∈ J, g.val v.val - v.val ∈ Q.L)
    (T : Module.End ℚ (moved g.val)) (sq : ∀ x, T (T x) = x)
    (act : ∀ v ∈ J, T v ∈ J)
    (anti : ∀ v, step g.val (T (step g.val v)) = T v) :
    False := by
  obtain ⟨A,y,ny,fix,rev,diff⟩ := orient Q g odd pow dim J full stable T sq act anti
  obtain ⟨d,b,eq,label⟩ := orbit_basis pow dim y ny
  have pg : g.val^(d+1) = 1 := by rw [eq,pow]
  have same := reflects pg A y fix rev b label
  obtain ⟨H,da,form,flat,ext⟩ := extend Q g (mirror b) (mirror_isometry Q b pg label)
  have ok : ∀ x ∈ Q.S, H x ∈ Q.L := by
    intro x hx
    obtain ⟨v,hv,h⟩ := proj x hx
    obtain ⟨z,hz,e⟩ := diff v hv
    have m := flat _ h
    rw [map_sub,ext] at m
    have bq : (mirror b v).val - v.val = g.val z.val - z.val := by
      rw [← same] at e
      exact congrArg Subtype.val e
    have t : H x = (g.val z.val - z.val) + x := by
      rw [← bq,sub_eq_iff_eq_add.mp m]
      abel
    rw [t]
    exact Q.L.add_mem (lift z hz) hx.1
  have mem := onto_symmetry Q H form ok mx ir
  exact mirror_det b (neg d eq) (da.symm.trans (det _ mem))

end PrimeMotion
end

/- ReversiblePrimes -/
section
namespace MirrorIdeal
open NumberField Ideal IsCyclotomicExtension IsCyclotomicExtension.Rat
open UniqueFactorizationMonoid
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]
  {q : ℕ} [pr : Fact q.Prime]
  (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]

omit [NumberField K] [IsCyclotomicExtension {19} ℚ K] pr hp in
theorem characteristic (a : ℕ) : (a : 𝓞 K) ∈ P ↔ q ∣ a := by
  simpa [Ideal.mem_span_singleton,Int.natCast_dvd_natCast] using
    (Ideal.mem_of_liesOver P (span {(q:ℤ)}) (a:ℤ)).symm

theorem mult_one (nd : ¬ q ∣ 19) :
    Multiset.count P (normalizedFactors (span {(q:𝓞 K)})) = 1 := by
  have h := ramificationIdx_eq_of_not_dvd q K P nd
  have ne : Ideal.map (algebraMap ℤ (𝓞 K)) (span {(q:ℤ)}) ≠ ⊥ := by
    simp [Ideal.map_span,pr.out.ne_zero]
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ _ ne] at h
  simpa [Ideal.map_span] using h

theorem disjoint_factors (nd : ¬ q ∣ 19) {x y : 𝓞 K} (prod : x*y = q)
    (hx : x ∈ P) (hy : y ∈ P) : False := by
  have nz : x*y ≠ 0 := by rw [prod];exact Nat.cast_ne_zero.mpr pr.out.ne_zero
  have a : span {x} ≠ (⊥ : Ideal (𝓞 K)) := by
    rw [Ne,span_singleton_eq_bot]
    exact left_ne_zero_of_mul nz
  have b : span {y} ≠ (⊥ : Ideal (𝓞 K)) := by
    rw [Ne,span_singleton_eq_bot]
    exact right_ne_zero_of_mul nz
  have one := mult_one P nd
  rw [← prod,← span_singleton_mul_span_singleton,normalizedFactors_mul a b,
    Multiset.count_add] at one
  have u : 0 < Multiset.count P (normalizedFactors (span {x})) :=
    Multiset.count_pos.mpr ((Ideal.mem_normalizedFactors_iff a).mpr
      ⟨hp,(span_singleton_le_iff_mem P).mpr hx⟩)
  have v : 0 < Multiset.count P (normalizedFactors (span {y})) :=
    Multiset.count_pos.mpr ((Ideal.mem_normalizedFactors_iff b).mpr
      ⟨hp,(span_singleton_le_iff_mem P).mpr hy⟩)
  omega

theorem divide_all [IsGalois ℚ K] (nd : ¬ q ∣ 19) (x : 𝓞 K)
    (test : ∀ σ : (𝓞 K) →+* (𝓞 K), σ x ∈ P) : (q : 𝓞 K) ∣ x := by
  classical
  by_cases e : x = 0
  · rw [e];exact dvd_zero _
  have a : span {(q:𝓞 K)} ≠ (⊥ : Ideal (𝓞 K)) := by simp [pr.out.ne_zero]
  have b : span {x} ≠ (⊥ : Ideal (𝓞 K)) := by simp [e]
  let p := span {(q:ℤ)}
  have pm : p.IsMaximal :=
    (isPrime_of_prime (prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp pr.out))).isMaximal
      (by simp [pr.out.ne_zero])
  have ne : p ≠ ⊥ := by simp [p,pr.out.ne_zero]
  rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_le_iff_mem,
    ← Ideal.dvd_iff_le,dvd_iff_normalizedFactors_le_normalizedFactors a b,
    Multiset.le_iff_count]
  intro Q
  by_cases h : Q ∈ normalizedFactors (span {(q:𝓞 K)})
  · have mem : Q ∈ p.primesOver (𝓞 K) := by
      rw [mem_primesOver_iff_mem_normalizedFactors _ ne]
      simpa [p,Ideal.map_span] using h
    obtain ⟨pq,lq⟩ := mem
    have hq : Q.LiesOver (span {(q:ℤ)}) := lq
    rw [mult_one Q nd]
    apply Multiset.count_pos.mpr
    apply (Ideal.mem_normalizedFactors_iff b).mpr
    refine ⟨pq,(span_singleton_le_iff_mem Q).mpr ?_⟩
    obtain ⟨σ,rfl⟩ := exists_smul_eq_of_isGaloisGroup (span {(q:ℤ)}) P Q (K ≃ₐ[ℚ] K)
    exact Ideal.mem_pointwise_smul_iff_inv_smul_mem.mpr
      (test (MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) σ⁻¹))
  rw [Multiset.count_eq_zero_of_notMem h]
  exact Nat.zero_le _

end MirrorIdeal
namespace MirrorIdeal
open Ideal
variable {R : Type} [CommRing R] [IsDomain R] {c : R ≃+* R} {I J : Ideal R}

def Reversible (c : R ≃+* R) (I : Ideal R) : Prop :=
  ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a*c a = b*c b ∧
    span {a} * I.map c = span {b} * I

theorem on_members (cc : Function.Involutive c) {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) (norm : a*c a = b*c b)
    (h : ∀ x ∈ I, ∃ y ∈ I, a*c x = b*y) : Reversible c I := by
  refine ⟨a,b,ha,hb,norm,le_antisymm ?_ ?_⟩
  · apply span_singleton_mul_le_iff.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (mem_map_iff_of_surjective c c.surjective).mp hz
    obtain ⟨y,hy,e⟩ := h x hx
    exact mem_span_singleton_mul.mpr ⟨y,hy,e.symm⟩
  apply span_singleton_mul_le_iff.mpr
  intro x hx
  obtain ⟨y,hy,e⟩ := h x hx
  refine mem_span_singleton_mul.mpr ⟨c y,mem_map_of_mem c hy,?_⟩
  have u := congrArg c e
  rw [map_mul,map_mul,cc x] at u
  apply mul_left_cancel₀ (show c b ≠ 0 from fun h => hb (c.injective (h.trans (map_zero c).symm)))
  calc
    _ = a * (c b * c y) := by ac_rfl
    _ = a * (c a * x) := by rw [u]
    _ = _ := by rw [← mul_assoc,norm];ac_rfl

omit [IsDomain R] in
theorem Reversible.members (h : Reversible c I) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a*c a = b*c b ∧
      ∀ x ∈ I, ∃ y ∈ I, a*c x = b*y := by
  obtain ⟨a,b,na,nb,n,e⟩ := h
  refine ⟨a,b,na,nb,n,?_⟩
  intro x hx
  obtain ⟨y,hy,f⟩ := mem_span_singleton_mul.mp
    (span_singleton_mul_le_iff.mp e.le (c x) (mem_map_of_mem c hx))
  exact ⟨y,hy,f.symm⟩

theorem invariant (h : I.map c = I) : Reversible c I :=
  ⟨1,1,one_ne_zero,one_ne_zero,rfl,by rw [h]⟩

theorem principal (cc : Function.Involutive c) (p : Submodule.IsPrincipal I) :
    Reversible c I := by
  obtain ⟨x,e⟩ := (Submodule.isPrincipal_iff I).mp p
  rw [Ideal.submodule_span_eq] at e
  rw [e]
  by_cases z : x = 0
  · apply invariant
    simp [z]
  refine ⟨x,c x,z,fun h => z (c.injective (h.trans (map_zero c).symm)),by rw [cc x,mul_comm],?_⟩
  rw [Ideal.map_span,Set.image_singleton,mul_comm]

theorem Reversible.mul (h : Reversible c I) (k : Reversible c J) :
    Reversible c (I*J) := by
  obtain ⟨a,b,na,nb,n,e⟩ := h
  obtain ⟨u,v,nu,nv,m,f⟩ := k
  refine ⟨a*u,b*v,mul_ne_zero na nu,mul_ne_zero nb nv,?_,?_⟩
  · rw [map_mul,map_mul,mul_mul_mul_comm a u,n,m,mul_mul_mul_comm]
  rw [Ideal.map_mul,← span_singleton_mul_span_singleton,← span_singleton_mul_span_singleton,
    mul_mul_mul_comm (span {a}),e,f,mul_mul_mul_comm]

omit [IsDomain R] in
theorem cancel [IsDedekindDomain R] (ne : I ≠ 0) (h : Reversible c I)
    (k : Reversible c (I*J)) : Reversible c J := by
  obtain ⟨a,b,na,nb,n,e⟩ := k
  obtain ⟨u,v,nu,nv,m,f⟩ := h
  refine ⟨a*v,b*u,mul_ne_zero na nv,mul_ne_zero nb nu,?_,?_⟩
  · rw [map_mul,map_mul,mul_mul_mul_comm a v,n,← m,mul_mul_mul_comm]
  rw [Ideal.map_mul] at e
  rw [← span_singleton_mul_span_singleton,← span_singleton_mul_span_singleton]
  apply mul_left_cancel₀ ne
  calc
    _ = span {a} * (span {v} * I) * J.map c := by ac_rfl
    _ = span {a} * (span {u} * I.map c) * J.map c := by rw [f]
    _ = span {u} * (span {a} * (I.map c * J.map c)) := by ac_rfl
    _ = _ := by rw [e];ac_rfl

end MirrorIdeal
namespace MirrorIdeal
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat
open Real Module ShortCyclo

theorem bound_19 (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {19} ℚ K] : bound K ≤ 110000 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply Nat.le_of_lt_succ
  change bound K < 110001
  unfold bound
  rw [Nat.floor_lt (by positivity),discr_prime 19 K,IsCyclotomicExtension.finrank (n:=19) K
    (Polynomial.cyclotomic.irreducible_rat (by decide)),nrComplexPlaces_eq_totient_div_two 19,
    Nat.totient_prime (by decide : Nat.Prime 19)]
  norm_num [Nat.factorial]
  have hs : √(5480386857784802185939 : ℝ) ≤ 75000000000 := by
    rw [Real.sqrt_le_iff];norm_num
  calc
    _ ≤ (4/(3.14:ℝ))^9 * (14889875 / 91507169819844 * 75000000000) := by
      gcongr; exact pi_gt_d2.le
    _ < 110001 := by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem residues {q k : ℕ} (prime : q.Prime) (gt : 1 < q^k) (le : q^k ≤ 110000)
    (con : q^k % 19 = 1) :
    q^9 % 19 = 18 ∨ q % 19 = 1 ∨ q = 7 ∨ q = 11 := by
  by_cases f : q^9 % 19 = 18
  · exact Or.inl f
  right
  by_cases e : q % 19 = 1
  · exact Or.inl e
  right
  have big : 4 ≤ q := by
    by_contra! h
    have := prime.two_le
    interval_cases q <;> norm_num at f
  have low : 3 ≤ k := by
    by_contra! h
    interval_cases k
    · simp at gt
    · simp [e] at con
    have t : ∀ i : Fin 19, i.val^2 % 19 = 1 → i.val = 1 ∨ i.val^9 % 19 = 18 :=
      by decide +kernel
    have a : (q%19)^2 % 19 = 1 := by rw [← Nat.pow_mod];exact con
    have b : (q%19)^9 % 19 ≠ 18 := by rw [← Nat.pow_mod];exact f
    exact e ((t ⟨q%19,by omega⟩ a).resolve_right b)
  have sm : q < 48 := by
    by_contra! h
    have d : 48^3 ≤ q^k := by gcongr;omega
    omega
  have sk : k < 9 := by
    by_contra! h
    have d : 4^9 ≤ q^k := by gcongr;omega
    omega
  have test : ∀ x : Fin 48, ∀ i : Fin 9,
      x.val.Prime → 3 ≤ i.val → x.val^9 % 19 ≠ 18 →
      x.val % 19 ≠ 1 → x.val^i.val % 19 = 1 → x.val = 7 ∨ x.val = 11 :=
    by decide +kernel
  exact test ⟨q,sm⟩ ⟨k,sk⟩ prime low f e con

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal ShortCyclo
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {c : (𝓞 K) ≃+* (𝓞 K)}

theorem all_of_small (cc : Function.Involutive c)
    (small : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime →
      absNorm P ≤ bound K → Reversible c P)
    (I : Ideal (𝓞 K)) : Reversible c I := by
  by_cases z : I = 0
  · apply invariant
    rw [z,Ideal.zero_eq_bot,Ideal.map_bot]
  let A : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero z⟩
  obtain ⟨B,eq,sz⟩ := NumberField.exists_ideal_in_class_of_norm_le (ClassGroup.mk0 A)⁻¹
  have le : absNorm B.val ≤ bound K := Nat.le_floor sz
  have nb : B.val ≠ 0 := nonZeroDivisors.coe_ne_zero B
  obtain ⟨x,_,e⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp eq
  have rev : Reversible c (B.val * I) := by
    apply principal cc
    refine (Submodule.isPrincipal_iff _).mpr ⟨x,?_⟩
    rw [Ideal.submodule_span_eq]
    exact e
  refine cancel nb ?_ rev
  have pf : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors B.val, Reversible c P := by
    intro P h
    obtain ⟨prime,sub⟩ := (Ideal.mem_normalizedFactors_iff nb).mp h
    have pn : P ≠ ⊥ := fun a => nb (bot_unique (a ▸ sub))
    apply small P pn prime
    exact (Nat.le_of_dvd (absNorm_pos_of_nonZeroDivisors B)
      (absNorm_dvd_absNorm_of_le sub)).trans le
  rw [← Ideal.prod_normalizedFactors_eq_self nb]
  generalize UniqueFactorizationMonoid.normalizedFactors B.val = t at pf ⊢
  clear eq sz le nb rev e
  induction t using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero]
    apply principal cc
    exact (Submodule.isPrincipal_iff _).mpr ⟨1,by rw [Ideal.submodule_span_eq];simp⟩
  | cons P l ih =>
    rw [Multiset.prod_cons]
    exact (pf P (Multiset.mem_cons_self _ _)).mul
      (ih (fun J h => pf J (Multiset.mem_cons_of_mem h)))

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal

theorem power_label {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {z : R} (hz : IsPrimitiveRoot z 19) (σ : R →+* R) :
    ∃ i : ℕ, 0 < i ∧ i < 19 ∧ σ z = z^i := by
  obtain ⟨i,hi,e⟩ := hz.eq_pow_of_pow_eq_one (show (σ z)^19 = 1 by
    rw [← map_pow,hz.pow_eq_one,map_one])
  refine ⟨i,?_,hi,e.symm⟩
  by_contra! u
  rw [show i = 0 by omega,pow_zero] at e
  have t := congrArg σ (hz.geom_sum_eq_zero (by decide))
  simp only [map_sum,map_pow,← e,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,map_zero] at t
  exact (by norm_num : (19 : R) ≠ 0) t

theorem reduce_pow {R : Type} [Monoid R] {z : R} (h : z^19 = 1) (j : ℕ) :
    z^j = z^(j%19) := by
  conv_lhs => rw [← Nat.mod_add_div j 19,pow_add,pow_mul,h,one_pow,mul_one]

theorem agree {R S : Type} [CommRing R] [CommRing S] {z : R}
    (gen : Algebra.adjoin ℤ ({z} : Set R) = ⊤) (f g : R →+* S) (eq : f z = g z) :
    ∀ x, f x = g x := by
  intro x
  have hx : x ∈ Algebra.adjoin ℤ ({z} : Set R) := by rw [gen];trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy => obtain rfl : y = z := hy;exact eq
  | algebraMap a => simp
  | add y w _ _ iy iw => rw [map_add,map_add,iy,iw]
  | mul y w _ _ iy iw => rw [map_mul,map_mul,iy,iw]

variable {K : Type} [Field K] {q : ℕ} [pr : Fact q.Prime]
    (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]

omit pr hp in
theorem residue_char : CharP ((𝓞 K) ⧸ P) q := by
  refine ⟨fun a => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem]
  simpa [Ideal.mem_span_singleton,Int.natCast_dvd_natCast] using
    (Ideal.mem_of_liesOver P (span {(q:ℤ)}) (a:ℤ)).symm

omit hp in
theorem frobenius_mem {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (gen : Algebra.adjoin ℤ ({z} : Set (𝓞 K)) = ⊤)
    (σ : (𝓞 K) →+* (𝓞 K)) (j : ℕ) (eq : σ z = z^(q^j%19))
    {x : 𝓞 K} (mem : x ∈ P) : σ x ∈ P := by
  have : CharP ((𝓞 K) ⧸ P) q := residue_char P
  let f := Ideal.Quotient.mk P
  let g := iterateFrobenius ((𝓞 K) ⧸ P) q j
  have h : f.comp σ z = g.comp f z := by
    change f (σ z) = (f z)^(q^j)
    rw [eq,← reduce_pow hz.pow_eq_one,map_pow]
  have e : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f.comp σ x = 0
  rw [agree gen _ _ h,RingHom.comp_apply,e,map_zero]

omit hp in
theorem fixed_prime {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (gen : Algebra.adjoin ℤ ({z} : Set (𝓞 K)) = ⊤)
    {c : (𝓞 K) ≃+* (𝓞 K)} (cc : Function.Involutive c)
    (cz : c z = z^18) (e : q^9 % 19 = 18) : Reversible c P := by
  have ok (x : 𝓞 K) (hx : x ∈ P) : c x ∈ P :=
    frobenius_mem P hz gen c.toRingHom 9 (by rw [e];exact cz) hx
  apply invariant
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_map_iff_of_surjective c c.surjective).mp hy
    exact ok _ hx
  intro y hy
  exact (mem_map_iff_of_surjective c c.surjective).mpr ⟨c y,ok y hy,cc y⟩

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal ShortCyclo IsCyclotomicExtension IsCyclotomicExtension.Rat
variable {K : Type} [Field K] [NumberField K]
  {c : (𝓞 K) ≃+* (𝓞 K)}

theorem prime_below (P : Ideal (𝓞 K)) [hp : P.IsPrime] (nz : P ≠ ⊥) :
    ∃ q : ℕ, q.Prime ∧ P.LiesOver (span {(q:ℤ)}) := by
  have : P.IsMaximal := hp.isMaximal nz
  obtain ⟨q,_,_,mem,pr,_⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  let r := absNorm (under ℤ P)
  have hr : P.LiesOver (span {(r:ℤ)}) := Int.liesOver_span_absNorm P
  have d : r ∣ q := (characteristic (q:=r) P q).mp mem
  have n : r ≠ 1 := by
    intro e
    have h := (characteristic (q:=r) P 1).mpr (by rw [e])
    rw [Nat.cast_one] at h
    exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  refine ⟨q,pr,?_⟩
  rwa [← ((Nat.dvd_prime pr).mp d).resolve_left n]

variable [IsCyclotomicExtension {19} ℚ K]

theorem small_cases (cc : Function.Involutive c)
    (self : ∀ q : ℕ, ∀ [Fact q.Prime], ∀ P : Ideal (𝓞 K),
      ∀ [P.IsPrime] [P.LiesOver (span {(q:ℤ)})], q^9%19 = 18 → Reversible c P)
    (split : ∀ q : ℕ, ∀ [Fact q.Prime], ∀ P : Ideal (𝓞 K),
      ∀ [P.IsPrime] [P.LiesOver (span {(q:ℤ)})], q%19 = 1 → Reversible c P)
    (third : ∀ q : ℕ, ∀ [Fact q.Prime], ∀ P : Ideal (𝓞 K),
      ∀ [P.IsPrime] [P.LiesOver (span {(q:ℤ)})], q = 7 ∨ q = 11 → Reversible c P)
    (I : Ideal (𝓞 K)) : Reversible c I := by
  refine all_of_small cc (fun P nz hp b => ?_) I
  obtain ⟨q,pr,hq⟩ := prime_below P nz
  have : Fact q.Prime := ⟨pr⟩
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  by_cases e : q = 19
  · subst q
    apply principal cc
    rw [eq_span_zeta_sub_one_of_liesOver' 19 K (zeta_spec 19 ℚ K) P]
    exact ⟨_,rfl⟩
  have le : q ^ (P.inertiaDeg ℤ) ≤ 110000 := by
    rw [Ideal.pow_inertiaDeg q P]
    exact b.trans (bound_19 K)
  obtain ⟨gt,h⟩ := norm_residue K P e
  rcases residues pr gt le h with u|u|u
  · exact self q P u
  · exact split q P u
  exact third q P u

end MirrorIdeal
namespace MirrorIdeal
variable {R : Type} [CommRing R]

def per (t : ℕ) (z : R) := (t:R) + (z+z^7+z^11)

def tailPer (t : ℕ) (z : R) :=
  per t (z^2) * per t (z^4) * per t (z^8) * per t (z^16) * per t (z^13)

theorem period_algebra (a b c d e f : R)
    (ad : a*d = 3+(c+f)) (be : b*e = 3+(a+d)) (cf : c*f = 3+(b+e))
    (s : (a+d)+(b+e)+(c+f) = -1)
    (p : (a+d)*(b+e)+(b+e)*(c+f)+(c+f)*(a+d) = -6)
    (t : (a+d)*(b+e)*(c+f) = 7) :
    a*(b*c*d*e*f) = 7 ∧ (1+a)*((1+b)*(1+c)*(1+d)*(1+e)*(1+f)) = 11 := by
  constructor
  · rw [show a*(b*c*d*e*f) = (a*d)*(b*e)*(c*f) from by ac_rfl,ad,be,cf]
    linear_combination 9*s + 3*p + t
  have x : (1+a)*(1+d) = 3-(b+e) := by linear_combination ad+s
  have y : (1+b)*(1+e) = 3-(c+f) := by linear_combination be+s
  have z : (1+c)*(1+f) = 3-(a+d) := by linear_combination cf+s
  rw [show (1+a)*((1+b)*(1+c)*(1+d)*(1+e)*(1+f)) =
    ((1+a)*(1+d))*((1+b)*(1+e))*((1+c)*(1+f)) from by ac_rfl,x,y,z]
  linear_combination -9*s + 3*p - t

set_option maxHeartbeats 3000000 in
theorem period_identity [IsDomain R] (z : R) (hz : IsPrimitiveRoot z 19) :
    per 0 z * tailPer 0 z = 7 ∧ per 1 z * tailPer 1 z = 11 := by
  have h := hz.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  have eq (k i : ℕ) : (z^k)^i = z^(k*i%19) := by
    rw [← pow_mul,← reduce_pow hz.pow_eq_one]
  unfold tailPer per
  simp only [Nat.cast_zero,Nat.cast_one,zero_add,eq]
  norm_num only [Nat.reduceMul,Nat.reduceMod]
  let a := z+z^7+z^11
  let b := z^2+z^14+z^3
  let c := z^4+z^9+z^6
  let d := z^8+z^18+z^12
  let e := z^16+z^17+z^5
  let f := z^13+z^15+z^10
  have aux := period_algebra a b c d e f
  have result : a*(b*c*d*e*f) = 7 ∧ (1+a)*((1+b)*(1+c)*(1+d)*(1+e)*(1+f)) = 11 := by
    apply aux <;> dsimp only [a,b,c,d,e,f]
    · linear_combination (-3+3*z-z^4+z^5-z^6+z^7-z^10+z^11) * h
    · linear_combination (-3+2*z+z^2-z^11+z^13) * h
    · linear_combination (-3+3*z-z^2+z^4-z^5+z^6) * h
    · linear_combination (1) * h
    · linear_combination (6-6*z+z^3+z^6-z^8+2*z^9+2*z^11-z^12+z^14+z^17) * h
    · linear_combination (-7+7*z+z^7+z^10-2*z^11+2*z^12+z^13+2*z^16-z^17+z^18-3*z^19+4*z^20+z^21-z^22+2*z^23+z^26+2*z^27-2*z^28+z^29+z^32) * h
  exact result

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal IsCyclotomicExtension IsCyclotomicExtension.Rat

def Triad (k : ℕ) : Prop := k = 1 ∨ k = 7 ∨ k = 11

instance (k : ℕ) : Decidable (Triad k) := by unfold Triad;infer_instance

theorem per_fixed {R : Type} [CommRing R] (t : ℕ) {z : R}
    (hz : z^19 = 1) {k : ℕ} (h : Triad k) :
    per t (z^k) = per t z := by
  rcases h with rfl|rfl|rfl
  · rw [pow_one]
  · unfold per
    rw [← pow_mul,← pow_mul,reduce_pow hz (7*7),reduce_pow hz (7*11)]
    norm_num
    abel
  unfold per
  rw [← pow_mul,← pow_mul,reduce_pow hz (11*7),reduce_pow hz (11*11)]
  norm_num
  abel

theorem complementary_factor {R : Type} [CommRing R] (t : ℕ) {z : R}
    (hz : z^19 = 1) {j : ℕ} (pos : 0 < j) (lt : j < 19) (outside : ¬ Triad j) :
    per t z ∣ tailPer t (z^j) := by
  have test : ∀ i : Fin 19, 0 < i.val → ¬ Triad i.val →
      Triad (i.val*2%19) ∨ Triad (i.val*4%19) ∨ Triad (i.val*8%19) ∨ Triad (i.val*16%19) ∨ Triad (i.val*13%19) := by decide +kernel
  have fact (k : ℕ) (u : Triad (j*k%19)) : per t ((z^j)^k) = per t z := by
    rw [← pow_mul,reduce_pow hz (j*k),per_fixed t hz u]
  unfold tailPer
  rcases test ⟨j,lt⟩ pos outside with h|h|h|h|h
  · rw [fact 2 h]
    apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;exact dvd_refl _
  · rw [fact 4 h]
    apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_right;exact dvd_refl _
  · rw [fact 8 h]
    apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_right;exact dvd_refl _
  · rw [fact 16 h]
    apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_right;exact dvd_refl _
  · rw [fact 13 h]
    apply dvd_mul_of_dvd_right;exact dvd_refl _

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]
    {q : ℕ} [pr : Fact q.Prime]
    (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]

theorem orbit_period {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (gen : Algebra.adjoin ℤ ({z} : Set (𝓞 K)) = ⊤)
    (q3 : q = 7 ∨ q = 11) (t : ℕ) (eq : per t z * tailPer t z = (q : 𝓞 K))
    (mem : per t z ∈ P) : Submodule.IsPrincipal P := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {19} ℚ K
  have nd : ¬ q ∣ 19 := by rcases q3 with rfl|rfl <;> decide
  refine (Submodule.isPrincipal_iff P).mpr ⟨per t z,?_⟩
  rw [Ideal.submodule_span_eq]
  apply le_antisymm _ ((span_singleton_le_iff_mem P).mpr mem)
  intro y hy
  apply mem_span_singleton.mpr
  have div : (q : 𝓞 K) ∣ y * tailPer t z := by
    apply divide_all P nd
    intro σ
    obtain ⟨j,pos,lt,e⟩ := power_label hz σ
    rw [map_mul]
    by_cases inside : Triad j
    · have find : ∃ i : ℕ, q^i%19 = j := by
        rcases q3 with rfl|rfl <;> rcases inside with rfl|rfl|rfl <;>
          first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩
      obtain ⟨i,u⟩ := find
      exact P.mul_mem_right _ (frobenius_mem P hz gen σ i (by rw [u,e]) hy)
    have d : per t z ∣ σ (tailPer t z) := by
      have h : σ (tailPer t z) = tailPer t (σ z) := by simp [tailPer,per]
      rw [h,e]
      exact complementary_factor t hz.pow_eq_one pos lt inside
    obtain ⟨w,hw⟩ := d
    rw [hw]
    exact P.mul_mem_left _ (P.mul_mem_right w mem)
  obtain ⟨w,hw⟩ := div
  refine ⟨w,mul_right_cancel₀ (show tailPer t z ≠ 0 from right_ne_zero_of_mul
    (show per t z * tailPer t z ≠ 0 by rw [eq];exact Nat.cast_ne_zero.mpr pr.out.ne_zero)) ?_⟩
  rw [hw,← eq]
  ac_rfl

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal IsCyclotomicExtension IsCyclotomicExtension.Rat
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]
    {q : ℕ} [pr : Fact q.Prime]
    (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]

theorem period_principal (q3 : q = 7 ∨ q = 11) : Submodule.IsPrincipal P := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let z := zeta 19 ℚ K
  have hz : IsPrimitiveRoot z 19 := zeta_spec 19 ℚ K
  let u := hz.toInteger
  have hu : IsPrimitiveRoot u 19 := hz.toInteger_isPrimitiveRoot
  have iden : ∃ t : ℕ, ∀ x : 𝓞 K, IsPrimitiveRoot x 19 →
      per t x * tailPer t x = (q:𝓞 K) := by
    rcases q3 with rfl|rfl
    · exact ⟨0,fun x hx => by simpa using (period_identity x hx).1⟩
    exact ⟨1,fun x hx => by simpa using (period_identity x hx).2⟩
  obtain ⟨t,prod⟩ := iden
  have mem : per t u * tailPer t u ∈ P :=
    (prod _ hu).symm ▸ ((characteristic (q:=q) P q).mpr (dvd_refl _))
  have main (i : ℕ) (cop : i.Coprime 19) (a : per t (u^i) ∈ P) : Submodule.IsPrincipal P := by
    have root := hz.pow_of_coprime i cop
    have eq : root.toInteger = u^i := by
      apply NumberField.RingOfIntegers.coe_injective
      rw [map_pow]
      exact (root.coe_toInteger).trans (congrArg (· ^ i) hz.coe_toInteger.symm)
    have gen := adjoin_singleton_eq_top root
    rw [eq] at gen
    exact orbit_period P (hu.pow_of_coprime i cop) gen q3 t (prod _ (hu.pow_of_coprime i cop)) a
  unfold tailPer at mem
  simp only [hp.mul_mem_iff_mem_or_mem] at mem
  rcases mem with h|((((h|h)|h)|h)|h)
  · exact main 1 (by decide) (by simpa using h)
  · exact main 2 (by decide) h
  · exact main 4 (by decide) h
  · exact main 8 (by decide) h
  · exact main 16 (by decide) h
  · exact main 13 (by decide) h

end MirrorIdeal
end

/- JacobiReversal -/
section
namespace MirrorIdeal
variable {F R : Type} [Field F] [Fintype F] [CommRing R] [IsDomain R]
    {z : R} {m : ℕ}

def RootOrZero (x : R) : Prop := x = 0 ∨ x^19 = 1

omit [Fintype F] in
theorem unique_root (hz : IsPrimitiveRoot z 19) (f : R →+* F)
    (hf : IsPrimitiveRoot (f z) 19)
    {x y : R} (hx : RootOrZero x) (hy : RootOrZero y) (e : f x = f y) : x = y := by
  rcases hx with rfl|h
  · rcases hy with rfl|k
    · rfl
    have u := congrArg f k
    rw [map_pow,← e,map_zero,zero_pow (by decide),map_one] at u
    exact (zero_ne_one u).elim
  rcases hy with rfl|k
  · have u := congrArg f h
    rw [map_pow,e,map_zero,zero_pow (by decide),map_one] at u
    exact (zero_ne_one u).elim
  obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one h
  obtain ⟨j,hj,rfl⟩ := hz.eq_pow_of_pow_eq_one k
  rw [map_pow,map_pow] at e
  rw [hf.pow_inj hi hj e]

theorem lift_character (hz : IsPrimitiveRoot z 19) (f : R →+* F)
    (hf : IsPrimitiveRoot (f z) 19) (pos : 0 < m) (card : Fintype.card F = 19*m+1) :
    ∃ χ : MulChar F R, (∀ x, RootOrZero (χ x)) ∧ ∀ x, f (χ x) = x^m := by
  classical
  have ex (x : F) : ∃ y : R, RootOrZero y ∧ f y = x^m := by
    by_cases n : x = 0
    · exact ⟨0,Or.inl rfl,by rw [n,map_zero,zero_pow pos.ne']⟩
    have h : (x^m)^19 = 1 := by
      rw [← pow_mul,mul_comm,show 19*m = Fintype.card F - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one x n
    obtain ⟨i,_,e⟩ := hf.eq_pow_of_pow_eq_one h
    exact ⟨z^i,Or.inr (by rw [pow_right_comm,hz.pow_eq_one,one_pow]),by rw [map_pow,e]⟩
  choose a ha fa using ex
  let χ : MulChar F R :=
    { toFun := a
      map_one' := unique_root hz f hf (ha 1) (Or.inr (one_pow _))
        (by rw [fa,one_pow,map_one])
      map_mul' := by
        intro x y
        apply unique_root hz f hf (ha _)
        · rcases ha x with h|h
          · exact Or.inl (by rw [h,zero_mul])
          rcases ha y with k|k
          · exact Or.inl (by rw [k,mul_zero])
          exact Or.inr (by rw [mul_pow,h,k,one_mul])
        rw [map_mul,fa,fa,fa,mul_pow]
      map_nonunit' := by
        intro x nx
        have e : x = 0 := Classical.byContradiction fun ne => nx (isUnit_iff_ne_zero.mpr ne)
        exact unique_root hz f hf (ha _) (Or.inl rfl)
          (by rw [fa,e,zero_pow pos.ne',map_zero]) }
  exact ⟨χ,ha,fa⟩

theorem label_power (hz : IsPrimitiveRoot z 19) (σ : R →+* R)
    {i : ℕ} (pos : 0 < i) (label : σ z = z^i)
    {x : R} (h : RootOrZero x) : σ x = x^i := by
  rcases h with rfl|h
  · rw [map_zero,zero_pow pos.ne']
  obtain ⟨j,_,e⟩ := hz.eq_pow_of_pow_eq_one h
  rw [← e,map_pow,label,pow_right_comm]

end MirrorIdeal
namespace MirrorIdeal
open Finset
variable {F R : Type} [Field F] [Fintype F] [CommRing R] {m : ℕ}

theorem jacobi_zero (a b : ℕ) (h : a+b < Fintype.card F - 1) :
    ∑ x : F, x^a * (1-x)^b = 0 := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero,mul_one]
    exact FiniteField.sum_pow_lt_card_sub_one F a (by omega)
  | succ b ih =>
    have e (x : F) : x^a * (1-x)^(b+1) = x^a * (1-x)^b - x^(a+1) * (1-x)^b := by ring
    simp only [e,sum_sub_distrib]
    rw [ih a (by omega),ih (a+1) (by omega),sub_zero]

theorem power_reduce {x : R} (hx : RootOrZero x) {j : ℕ} (pos : 0 < j%19) :
    x^j = x^(j%19) := by
  rcases hx with rfl|u
  · rw [zero_pow (show j ≠ 0 by omega),zero_pow pos.ne']
  conv_lhs => rw [← Nat.mod_add_div j 19,pow_add,pow_mul,u,one_pow,mul_one]

noncomputable def J (χ : MulChar F R) (a b : ℕ) := jacobiSum (χ^a) (χ^b)

theorem local_vanish [IsDomain R] (card : Fintype.card F = 19*m+1) (positive : 0 < m)
    {z : R} (hz : IsPrimitiveRoot z 19)
    (χ : MulChar F R) (root : ∀ x, RootOrZero (χ x))
    (f : R →+* F) (val : ∀ x, f (χ x) = x^m)
    (σ : R →+* R) {i : ℕ} (pos : 0 < i) (label : σ z = z^i)
    {a b : ℕ} (ha : 0 < i*a%19) (hb : 0 < i*b%19) (lt : (i*a%19)+(i*b%19) < 19) :
    f (σ (J χ a b)) = 0 := by
  have rule (x : F) (d : ℕ) (hd : 0 < i*d%19) : f (σ ((χ^d) x)) = x^(m*(i*d%19)) := by
    rw [MulChar.pow_apply' χ (show d ≠ 0 by intro e;rw [e,mul_zero,Nat.zero_mod] at hd;omega),
      map_pow,label_power hz σ pos label (root x),← pow_mul,power_reduce (root x) hd,
      map_pow,val,pow_mul]
  unfold J jacobiSum
  rw [map_sum,map_sum]
  simp only [map_mul,rule _ a ha,rule _ b hb]
  apply jacobi_zero
  rw [card,Nat.add_sub_cancel,← Nat.left_distrib,mul_comm 19]
  exact Nat.mul_lt_mul_of_pos_left lt positive

end MirrorIdeal
namespace MirrorIdeal
open NumberField
variable {F R : Type} [Field F] [Fintype F] [CommRing R] [IsDomain R]
    {m : ℕ}

theorem character_order (card : Fintype.card F = 19*m+1) (positive : 0 < m)
    (χ : MulChar F R) (root : ∀ x, RootOrZero (χ x))
    (f : R →+* F) (val : ∀ x, f (χ x) = x^m) : orderOf χ = 19 := by
  classical
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply MulChar.ext
    intro x
    rw [MulChar.pow_apply_coe,MulChar.one_apply_coe]
    exact (root x).resolve_left (x.isUnit.map χ).ne_zero
  intro e
  have size : m < Nat.card Fˣ := by rw [Nat.card_eq_fintype_card,Fintype.card_units,card];omega
  obtain ⟨x,nx⟩ := exists_pow_ne_one_of_isCyclic positive.ne' size
  apply nx
  apply Units.ext
  change (x:F)^m = 1
  rw [← val,e,MulChar.one_apply_coe,map_one]

omit [Fintype F] in
theorem conjugate_character {z : R} (hz : IsPrimitiveRoot z 19)
    (c : R ≃+* R) (cz : c z = z^18)
    (χ : MulChar F R) (root : ∀ x, RootOrZero (χ x)) (k : ℕ) :
    (χ^k).ringHomComp c.toRingHom = (χ^k)⁻¹ := by
  have base : χ.ringHomComp c.toRingHom = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply MulChar.ext
    intro x
    rw [MulChar.mul_apply,MulChar.one_apply_coe,MulChar.ringHomComp_apply,
      label_power hz c.toRingHom (by decide : 0 < 18) cz (root x),← pow_succ]
    exact (root x).resolve_left (x.isUnit.map χ).ne_zero
  rw [← MulChar.ringHomComp_pow,base,inv_pow]

omit [IsDomain R] in
theorem multiply_conjugate {K : Type} [Field K] (j : R →+* K)
    (inj : Function.Injective j) (diff : ringChar K ≠ ringChar F)
    (c : R ≃+* R) (χ ψ : MulChar F R)
    (hc : χ.ringHomComp c.toRingHom = χ⁻¹) (pc : ψ.ringHomComp c.toRingHom = ψ⁻¹)
    (ne : χ ≠ 1) (pe : ψ ≠ 1) (both : χ*ψ ≠ 1) :
    jacobiSum χ ψ * c (jacobiSum χ ψ) = (Fintype.card F : R) := by
  change jacobiSum χ ψ * c.toRingHom (jacobiSum χ ψ) = _
  rw [← jacobiSum_ringHomComp,hc,pc]
  apply inj
  rw [map_mul,← jacobiSum_ringHomComp,← jacobiSum_ringHomComp,
    ← MulChar.ringHomComp_inv,← MulChar.ringHomComp_inv,map_natCast]
  apply jacobiSum_mul_jacobiSum_inv diff
    ((MulChar.ringHomComp_ne_one_iff inj).mpr ne) ((MulChar.ringHomComp_ne_one_iff inj).mpr pe)
  rw [← MulChar.ringHomComp_mul]
  exact (MulChar.ringHomComp_ne_one_iff inj).mpr both

theorem jacobi_norm {K : Type} [Field K] [CharZero K] {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (c : (𝓞 K) ≃+* (𝓞 K)) (cz : c z = z^18)
    (χ : MulChar F (𝓞 K)) (root : ∀ x, RootOrZero (χ x))
    (order : orderOf χ = 19) {a b : ℕ} (na : ¬ 19 ∣ a) (nb : ¬ 19 ∣ b)
    (nab : ¬ 19 ∣ a+b) : J χ a b * c (J χ a b) = (Fintype.card F : 𝓞 K) := by
  have h (i : ℕ) (d : ¬ 19 ∣ i) : χ^i ≠ 1 := by
    rw [Ne,← orderOf_dvd_iff_pow_eq_one,order]
    exact d
  have diff : ringChar K ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  exact multiply_conjugate (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective diff
    c _ _ (conjugate_character hz c cz χ root a) (conjugate_character hz c cz χ root b)
    (h a na) (h b nb) (by rw [← pow_add];exact h _ nab)

end MirrorIdeal
namespace MirrorIdeal
open Ideal NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat

def Vanishes (i a b : ℕ) : Prop :=
  0 < i*a%19 ∧ 0 < i*b%19 ∧ i*a%19+i*b%19 < 19

instance (i a b : ℕ) : Decidable (Vanishes i a b) := by unfold Vanishes;infer_instance

theorem coverage {i : ℕ} (pos : 0 < i) (lt : i < 19) :
    Vanishes i 4 8 ∨ Vanishes (i*18%19) 8 16 ∨ i = 18 := by
  have test : ∀ j : Fin 19, 0 < j.val →
      Vanishes j.val 4 8 ∨ Vanishes (j.val*18%19) 8 16 ∨ j.val = 18 :=
    by decide +kernel
  exact test ⟨i,lt⟩ pos

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]
  {q m : ℕ} [pr : Fact q.Prime]
  (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]
  {c : (𝓞 K) ≃+* (𝓞 K)}

theorem use_pair (nd : ¬ q ∣ 19)
    (cc : Function.Involutive c) (A B : 𝓞 K)
    (pa : A*c A = q) (pb : B*c B = q)
    (ma : A ∈ P) (mb : c B ∈ P)
    (test : ∀ σ : (𝓞 K) →+* (𝓞 K), σ A ∈ P ∨ σ (c B) ∈ P ∨ ∀ x, σ (c x) = x) :
    Reversible c P := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {19} ℚ K
  have nz : (q : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr pr.out.ne_zero
  have na : A ≠ 0 := left_ne_zero_of_mul (pa.symm ▸ nz : A*c A ≠ 0)
  have nb : B*c B ≠ 0 := by rw [pb];exact nz
  apply on_members cc na (left_ne_zero_of_mul nb) (pa.trans pb.symm)
  intro x hx
  have d : (q:𝓞 K) ∣ (A*c x) * c B := by
    apply divide_all P nd
    intro σ
    rw [map_mul,map_mul]
    rcases test σ with a|b|e
    · exact P.mul_mem_right _ (P.mul_mem_right _ a)
    · exact P.mul_mem_left _ b
    rw [e]
    exact P.mul_mem_right _ (P.mul_mem_left _ hx)
  obtain ⟨y,hy⟩ := d
  have e : A*c x = B*y := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul nb)
    rw [hy,← pb]
    ac_rfl
  have yP : B*y ∈ P := by rw [← e];exact P.mul_mem_right _ ma
  exact ⟨y,(hp.mem_or_mem yP).resolve_left (fun h => disjoint_factors P nd pb h mb),e⟩

theorem split_witness {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (gen : Algebra.adjoin ℤ ({z} : Set (𝓞 K)) = ⊤)
    (cc : Function.Involutive c) (cz : c z = z^18)
    (nd : ¬ q ∣ 19) {F : Type} [Field F] [Fintype F]
    (card : Fintype.card F = q) (size : q = 19*m+1) (pos : 0 < m)
    (f : (𝓞 K) →+* F) (ker : ∀ y, f y = 0 ↔ y ∈ P) (hf : IsPrimitiveRoot (f z) 19) :
    Reversible c P := by
  obtain ⟨χ,root,val⟩ := lift_character hz f hf pos (card.trans size)
  have ord := character_order (card.trans size) pos χ root f val
  have n4 : J χ 4 8 * c (J χ 4 8) = q :=
    (jacobi_norm hz c cz χ root ord (by decide) (by decide) (by decide)).trans
      (congrArg Nat.cast card)
  have n8 : J χ 8 16 * c (J χ 8 16) = q :=
    (jacobi_norm hz c cz χ root ord (by decide) (by decide) (by decide)).trans
      (congrArg Nat.cast card)
  have mem (σ : (𝓞 K) →+* (𝓞 K)) {i a b : ℕ} (l : σ z = z^i)
      (h : Vanishes i a b) : σ (J χ a b) ∈ P := by
    have ip : 0 < i := Nat.pos_of_ne_zero (fun e => by
      have t := h.1
      simp [e] at t)
    exact (ker _).mp (local_vanish (card.trans size) pos hz χ root f val
      σ ip l h.1 h.2.1 h.2.2)
  refine use_pair P nd cc _ _ n4 n8
    (mem (RingHom.id _) (show RingHom.id _ z = z^1 by rw [pow_one];rfl)
      (by decide : Vanishes 1 4 8))
    (mem c.toRingHom cz (by decide : Vanishes 18 8 16)) ?_
  intro σ
  obtain ⟨i,ip,lt,l⟩ := power_label hz σ
  have l' : σ.comp c.toRingHom z = z^(i*18%19) := by
    change σ (c z) = _
    rw [cz,map_pow,l,← pow_mul,reduce_pow hz.pow_eq_one]
  rcases coverage ip lt with h|h|e
  · exact Or.inl (mem σ l h)
  · exact Or.inr (Or.inl (mem (σ.comp c.toRingHom) l' h))
  right;right
  have fix : σ.comp c.toRingHom z = RingHom.id _ z := by rw [l',e];norm_num
  exact agree gen _ _ fix

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal IsCyclotomicExtension IsCyclotomicExtension.Rat
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]
    {q : ℕ} [pr : Fact q.Prime]
    (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]
    {c : (𝓞 K) ≃+* (𝓞 K)}

theorem split_prime {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (gen : Algebra.adjoin ℤ ({z} : Set (𝓞 K)) = ⊤)
    (cc : Function.Involutive c) (cz : c z = z^18) (spl : q%19 = 1) :
    Reversible c P := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have nd : ¬ q ∣ 19 := by
    intro d
    have := (Nat.prime_dvd_prime_iff_eq pr.out (by decide : Nat.Prime 19)).mp d
    omega
  have deg : P.inertiaDeg ℤ = 1 := by
    have e : (q:ZMod 19) = 1 := by
      apply ZMod.val_injective
      rw [ZMod.val_natCast,ZMod.val_one,spl]
    rw [inertiaDeg_eq_of_not_dvd q K P nd,e,orderOf_one]
  have : P.IsMaximal := .of_liesOver_isMaximal P (span {(q:ℤ)})
  let F := (𝓞 K) ⧸ P
  let : Field F := Ideal.Quotient.field P
  have size : Nat.card F = q := by
    have h := Ideal.pow_inertiaDeg q P
    rw [deg,pow_one,Ideal.absNorm_apply,Submodule.cardQuot_apply] at h
    exact h.symm
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [size];exact pr.out.ne_zero)
  let : Fintype F := Fintype.ofFinite F
  let f := Ideal.Quotient.mk P
  have ker (x) : f x = 0 ↔ x ∈ P := Ideal.Quotient.eq_zero_iff_mem
  have ne : f z ≠ 1 := by
    intro e
    have t := congrArg f (hz.geom_sum_eq_zero (by decide))
    simp only [map_sum,map_pow,e,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_one,map_zero] at t
    apply nd
    apply (characteristic (q:=q) P 19).mp
    apply (ker _).mp
    rw [map_natCast]
    exact t
  have ord : orderOf (f z) = 19 := orderOf_eq_prime
    (by rw [← map_pow,hz.pow_eq_one,map_one]) ne
  have hf : IsPrimitiveRoot (f z) 19 := ord ▸ IsPrimitiveRoot.orderOf (f z)
  have card : Fintype.card F = q := by rw [← Nat.card_eq_fintype_card,size]
  exact split_witness (m:=q/19) P hz gen cc cz nd card (by omega)
    (by have := pr.out.two_le;omega) f ker hf

end MirrorIdeal
namespace MirrorIdeal
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]

theorem conjugation_19 :
    ∃ C : K ≃ₐ[ℚ] K, Function.Involutive C ∧ C (zeta 19 ℚ K) = zeta 19 ℚ K ^ 18 := by
  let z := zeta 19 ℚ K
  have hz := zeta_spec 19 ℚ K
  have h := hz.pow_of_coprime 18 (by decide)
  have ir := Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 19)
  let C := fromZetaAut h ir
  have cz : C z = z^18 := fromZetaAut_spec h ir
  refine ⟨C,?_,cz⟩
  have fix : C.toAlgHom.comp C.toAlgHom = AlgHom.id ℚ K := by
    apply (hz.powerBasis ℚ).algHom_ext
    rw [hz.powerBasis_gen ℚ]
    change C (C z) = z
    rw [cz,map_pow,cz,← pow_mul,reduce_pow hz.pow_eq_one]
    norm_num
    rfl
  exact fun x => congrArg (fun f : K →ₐ[ℚ] K => f x) fix

theorem integer_reversal (C : K ≃ₐ[ℚ] K) (cc : Function.Involutive C)
    (cz : C (zeta 19 ℚ K) = zeta 19 ℚ K ^ 18) :
    ∃ c : (𝓞 K) ≃+* (𝓞 K), (∀ x : 𝓞 K, (c x : K) = C x) ∧
      ∀ I : Ideal (𝓞 K), Reversible c I := by
  let c := (RingOfIntegers.mapAlgEquiv C).toRingEquiv
  have lift (x : 𝓞 K) : (c x : K) = C x := rfl
  have inv : Function.Involutive c := by
    intro x
    apply RingOfIntegers.coe_injective
    change (c (c x) : K) = (x:K)
    rw [lift,lift,cc x]
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hz := zeta_spec 19 ℚ K
  let u := hz.toInteger
  have hu : IsPrimitiveRoot u 19 := hz.toInteger_isPrimitiveRoot
  have gen : Algebra.adjoin ℤ ({u} : Set (𝓞 K)) = ⊤ := adjoin_singleton_eq_top hz
  have act : c u = u^18 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    change (c u : K) = (u:K)^18
    rw [lift]
    exact cz
  refine ⟨c,lift,small_cases inv ?_ ?_ ?_⟩
  · intro q _ P _ _ e
    exact fixed_prime P hu gen inv act e
  · intro q _ P _ _ e
    exact split_prime P hu gen inv act e
  intro q _ P _ _ e
  exact principal inv (period_principal P e)

end MirrorIdeal
end

/- NineteenComparison -/
section
namespace MirrorIdeal
open NumberField Ideal
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K]

theorem integral_form [NumberField K] (A : Submodule (𝓞 K) K) (fg : A.FG) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∃ I : Ideal (𝓞 K),
      ∀ x : K, x ∈ A ↔ ∃ y ∈ I, (d:K)*x = (y:K) := by
  let B : FractionalIdeal (𝓞 K)⁰ K := ⟨A,FractionalIdeal.isFractional_of_fg fg⟩
  let d := B.den
  have nd : d.val ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have n : (d.val:K) ≠ 0 := fun h => nd (RingOfIntegers.coe_injective h)
  refine ⟨d.val,nd,B.num,?_⟩
  intro x
  let J := Submodule.map (Algebra.linearMap (𝓞 K) K) B.num
  have e : d • A = J := B.den_mul_self_eq_num
  have eq : x ∈ A ↔ (d.val:K)*x ∈ J := by
    rw [← e]
    constructor
    · intro hx
      exact ⟨x,hx,rfl⟩
    rintro ⟨y,hy,t⟩
    have u : (d.val:K)*y = (d.val:K)*x := t
    rwa [← mul_left_cancel₀ n u]
  rw [eq]
  exact ⟨fun ⟨y,hy,t⟩ => ⟨y,hy,t.symm⟩,fun ⟨y,hy,t⟩ => ⟨y,hy,t.symm⟩⟩

variable [Algebra ℚ K]

theorem conjugate_scale (C : K ≃ₐ[ℚ] K) (cc : Function.Involutive C)
    {a b d : K} (norm : a * C a = b * C b) (nb : b ≠ 0) (nd : d ≠ 0) :
    let t := (a * C d)/(b*d)
    t * C t = 1 := by
  have n : C d ≠ 0 := fun e => nd (C.injective (e.trans (map_zero C).symm))
  have b' : C b ≠ 0 := fun e => nb (C.injective (e.trans (map_zero C).symm))
  dsimp
  rw [map_div₀,map_mul,map_mul,cc d,div_mul_div_comm,div_eq_one_iff_eq
    (mul_ne_zero (mul_ne_zero nb nd) (mul_ne_zero b' n))]
  calc
    _ = (a * C a) * (C d * d) := by ac_rfl
    _ = _ := by rw [norm];ac_rfl

theorem adjust (C : K ≃ₐ[ℚ] K) (cc : Function.Involutive C)
    (c : (𝓞 K) ≃+* (𝓞 K)) (lift : ∀ x : 𝓞 K, (c x : K) = C x)
    (A : Submodule (𝓞 K) K) (d : 𝓞 K) (nd : d ≠ 0)
    (I : Ideal (𝓞 K)) (rev : Reversible c I)
    (same : ∀ x : K, x ∈ A ↔ ∃ y ∈ I, (d:K)*x = (y:K)) :
    ∃ t : K, t * C t = 1 ∧ ∀ x ∈ A, t * C x ∈ A := by
  obtain ⟨a,b,_,nb,norm,act⟩ := rev.members
  have b' : (b:K) ≠ 0 := fun h => nb (RingOfIntegers.coe_injective h)
  have d' : (d:K) ≠ 0 := fun h => nd (RingOfIntegers.coe_injective h)
  have norm' : (a:K)*C a = (b:K)*C b := by
    rw [← lift,← lift,← map_mul,← map_mul,norm]
  let t := ((a:K) * C d) / ((b:K)*d)
  refine ⟨t,conjugate_scale C cc norm' b' d',?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := (same x).mp hx
  obtain ⟨w,hw,r⟩ := act y hy
  refine (same _).mpr ⟨w,hw,?_⟩
  have h : (a:K)*((C d)*(C x)) = (b:K)*w := by
    rw [← map_mul,e,← lift,← map_mul,← map_mul,r]
  unfold t
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_eq_iff (mul_ne_zero b' d')]
  calc
    _ = ((a:K) * (C d * C x)) * d := by ac_rfl
    _ = _ := by rw [h];ac_rfl

end MirrorIdeal
namespace PrimeMotion
open Module Shortest NumberField IsCyclotomicExtension MirrorIdeal
open scoped nonZeroDivisors
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V]

theorem automatic_reversal {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {19} ℚ K] (a : V ≃ₗ[ℚ] V) (pow : a^19 = 1)
    (dim : finrank ℚ (moved a) = 18)
    (L : Submodule ℤ (moved a)) [Module.Finite ℤ L]
    (stable : ∀ v ∈ L, step a v ∈ L) :
    ∃ T : Module.End ℚ (moved a), (∀ x, T (T x) = x) ∧ (∀ v ∈ L, T v ∈ L) ∧
      ∀ v, step a (T (step a v)) = T v := by
  have pr : Fact (Nat.Prime 19) := ⟨by decide⟩
  have : Nontrivial (moved a) := finrank_pos_iff.mp (by omega : 0 < finrank ℚ (moved a))
  let z := zeta 19 ℚ K
  have hz : IsPrimitiveRoot z 19 := zeta_spec 19 ℚ K
  obtain ⟨ρ,hρ⟩ := field_representation pow hz
  have rk : finrank ℚ K = 19-1 := (IsCyclotomicExtension.Rat.finrank 19 K).trans
    (Nat.totient_prime pr.out)
  obtain ⟨f,hf⟩ := identify ρ (by omega)
  have step_f (x : K) : step a (f x) = f (z*x) := by rw [hf,hρ]
  have st (x : K) (hx : f x ∈ L) : f (z*x) ∈ L := by rw [← step_f];exact stable _ hx
  let A : Submodule (𝓞 K) K :=
    { carrier := {x | f x ∈ L}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change f (x+y) ∈ L
        rw [map_add]
        exact L.add_mem hx hy
      smul_mem' := fun b {x} hx => stable_integer hz f.toLinearMap L st b x hx }
  have fg := fg_pullback f.toLinearMap f.injective L A (fun _ h => h)
  obtain ⟨C,cc,cz⟩ := conjugation_19 (K:=K)
  obtain ⟨c,lift,all⟩ := integer_reversal C cc cz
  obtain ⟨d,nd,I,same⟩ := integral_form A fg
  obtain ⟨t,norm,pres⟩ := adjust C cc c lift A d nd I (all I) same
  let T : Module.End ℚ (moved a) := f.toLinearMap.comp
    ((t • C.toLinearMap).comp f.symm.toLinearMap)
  have act (x : K) : T (f x) = f (t * C x) := by
    change f (t * C (f.symm (f x))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨T,?_,?_,?_⟩
  · intro w
    obtain ⟨x,rfl⟩ := f.surjective w
    rw [act,act,map_mul C,cc x,← mul_assoc,norm,one_mul]
  · intro w hw
    obtain ⟨x,rfl⟩ := f.surjective w
    rw [act]
    exact pres _ hw
  intro w
  obtain ⟨x,rfl⟩ := f.surjective w
  rw [step_f,act,step_f,act,map_mul C]
  have one : z*C z = 1 := by
    have ze : C z = z^18 := cz
    rw [ze,← pow_succ']
    exact hz.pow_eq_one
  congr 1
  calc
    _ = (z*C z) * (t*C x) := by ac_rfl
    _ = _ := by rw [one,one_mul]

end PrimeMotion
end

/- RootBlocks -/
section
namespace RootGeometry
open Module LowRank
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

def Irred (G : Subgroup (V ≃ₗ[ℚ] V)) : Prop :=
  ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤

end RootGeometry
end

/- RationalMax -/
section
namespace RationalJordan
open Module Subgroup LowRank RootGeometry Shortest FreeJordan
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G H : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ}

def Full (G : Subgroup (V ≃ₗ[ℚ] V)) : Prop :=
  ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K

variable [Finite G]
end RationalJordan
end

/- MatchLattice — Comparison with a model subgroup at an odd prime. -/
section
namespace RationalMatch
open Module Matrix
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {n : ℕ}

private theorem stable_lattice (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    ∃ L : Submodule ℤ V, Module.Finite ℤ L ∧ Module.Free ℤ L ∧ finrank ℤ L = n ∧
      ∀ g : G, ∀ x ∈ L, g.val x ∈ L := by
  classical
  let b := Module.finBasisOfFinrankEq ℚ V hn
  let v : G × Fin n → V := fun gi => gi.1.val (b gi.2)
  let L := Submodule.span ℤ (Set.range v)
  have stable (g : G) : L ≤ L.comap (g.val.toLinearMap.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k,i⟩,rfl⟩
    exact Submodule.subset_span (s := Set.range v) ⟨(g*k,i),rfl⟩
  have mem (i : Fin n) : b i ∈ L :=
    Submodule.subset_span ⟨(1,i),rfl⟩
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range v)
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans ℚ
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  refine ⟨L,inferInstance,inferInstance,le_antisymm ?_ ?_,fun g _ hx => stable g hx⟩
  · let c := Module.finBasis ℤ L
    have li : LinearIndependent ℚ (L.subtype ∘ c) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mp
        (c.linearIndependent.map' L.subtype L.ker_subtype)
    simpa [hn] using li.fintype_card_le_finrank
  · let w : Fin n → L := fun i => ⟨b i,mem i⟩
    have li : LinearIndependent ℤ w := LinearIndependent.of_comp L.subtype
      ((LinearIndependent.iff_fractionRing ℤ ℚ).mpr b.linearIndependent)
    simpa using li.fintype_card_le_finrank

theorem integral_coordinates (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    ∃ (B : Basis (Fin n) ℚ V) (f : G →* GL (Fin n) ℤ), Function.Injective f ∧
      ∀ g : G, (algebraMap ℤ ℚ).mapMatrix (f g).val =
        LinearMap.toMatrix B B g.val.toLinearMap := by
  classical
  obtain ⟨L,fin,free,rank,stable⟩ := stable_lattice hn G
  let b := Module.finBasisOfFinrankEq ℤ L rank
  have li : LinearIndependent ℚ (L.subtype ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' L.subtype L.ker_subtype)
  have sz : Fintype.card (Fin n) = finrank ℚ V := by simp [hn]
  let B := basisOfLinearIndependentOfCardEqFinrank' _ li sz
  have same (i : Fin n) : B i = (b i).val :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ li sz) i
  have coords (i : Fin n) (x : L) :
      algebraMap ℤ ℚ (b.repr x i) = B.repr x.val i := by
    have h : (Algebra.linearMap ℤ ℚ).comp (b.coord i) =
        ((B.coord i).restrictScalars ℤ).comp L.subtype := by
      apply b.ext
      intro j
      change algebraMap ℤ ℚ (b.repr (b j) i) = B.repr (b j).val i
      rw [← same,b.repr_self_apply,B.repr_self_apply]
      split <;> simp
    exact DFunLike.congr_fun h x
  let r : G →* Module.End ℤ L :=
    { toFun := fun g => (g.val.toLinearMap.restrictScalars ℤ).restrict (stable g)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let M : G →* Matrix (Fin n) (Fin n) ℤ :=
    { toFun := fun g => LinearMap.toMatrix b b (r g)
      map_one' := by rw [map_one,LinearMap.toMatrix_one]
      map_mul' := by intro g h; rw [map_mul,LinearMap.toMatrix_mul] }
  have matrices (g : G) :
      (algebraMap ℤ ℚ).mapMatrix (M g) = LinearMap.toMatrix B B g.val.toLinearMap := by
    ext i j
    change algebraMap ℤ ℚ ((LinearMap.toMatrix b b (r g)) i j) = _
    rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,coords,same]
    rfl
  refine ⟨B,M.toHomUnits,?_,matrices⟩
  · intro g h eq
    have e : M g = M h := congrArg Units.val eq
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply (LinearMap.toMatrix B B).injective
    rw [← matrices,← matrices,e]

end RationalMatch
end

/- MatchAverage -/
section
namespace RationalMatch
open Module Matrix
variable {n q : ℕ} [Fact q.Prime]
variable {X : Type} [Group X] [Finite X]

abbrev red (n q : ℕ) := GeneralLinearGroup.map (n:=Fin n) (Int.castRingHom (ZMod q))

omit [Fact q.Prime] in
theorem red_val (g : GL (Fin n) ℤ) :
    (Int.castRingHom (ZMod q)).mapMatrix g.val = (red n q g).val := by
  rfl

theorem integer_lift (A B : X →* GL (Fin n) ℤ)
    (h : ¬ q ∣ Nat.card X) (w : GL (Fin n) (ZMod q))
    (eq : ∀ x, red n q (A x)*w = w*red n q (B x)) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.det ≠ 0 ∧
      ∀ x, (A x).val * M = M * (B x).val := by
  classical
  let := Fintype.ofFinite X
  let r := Int.castRingHom (ZMod q)
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ↑(w.val i j).val
  have eu : r.mapMatrix U = w.val := by
    ext i j
    simp [U,r]
  let T (x : X) := (A x).val * U * (B x⁻¹).val
  let M := ∑ x, T x
  have fixed (x : X) : r.mapMatrix (T x) = w.val := by
    unfold T
    rw [map_mul,map_mul,eu,red_val,red_val]
    change ((red n q (A x) * w) * red n q (B x⁻¹)).val = w.val
    rw [eq, mul_assoc,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,mul_one]
  have redM : r.mapMatrix M = (Nat.card X : ZMod q) • w.val := by
    rw [show M = ∑ x, T x by rfl,map_sum]
    simp only [fixed,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul]
  refine ⟨M,?_,?_⟩
  · have nz : (Nat.card X : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h
    have d : r M.det ≠ 0 := by
      rw [RingHom.map_det,redM,Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ nz) (GeneralLinearGroup.det w).ne_zero
    intro e
    exact d (by rw [e,map_zero])
  intro x
  have step (y : X) : (A x).val * T y = T (x*y) * (B x).val := by
    simp only [T,_root_.mul_inv_rev,map_mul,Units.val_mul,mul_assoc]
    rw [← Units.val_mul (B (x⁻¹)),← map_mul,inv_mul_cancel,map_one,Units.val_one,mul_one]
  unfold M
  rw [Finset.mul_sum,Finset.sum_mul]
  simp only [step]
  exact Equiv.sum_comp (Equiv.mulLeft x) (fun y => T y * (B x).val)

end RationalMatch
end

/- MatchLift -/
section
namespace RationalMatch
open Module Matrix
variable {n q : ℕ} [Fact q.Prime] {X : Type} [Group X] [Finite X]
  {V U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

theorem rational_lift (a : Basis (Fin n) ℚ V) (b : Basis (Fin n) ℚ U)
    (A B : X →* GL (Fin n) ℤ) (f : X → V ≃ₗ[ℚ] V) (g : X → U ≃ₗ[ℚ] U)
    (ea : ∀ x, (algebraMap ℤ ℚ).mapMatrix (A x).val =
      LinearMap.toMatrix a a (f x).toLinearMap)
    (eb : ∀ x, (algebraMap ℤ ℚ).mapMatrix (B x).val =
      LinearMap.toMatrix b b (g x).toLinearMap)
    (h : ¬ q ∣ Nat.card X) (w : GL (Fin n) (ZMod q))
    (eq : ∀ x, red n q (A x)*w = w*red n q (B x)) :
    ∃ e : U ≃ₗ[ℚ] V, ∀ x u, f x (e u) = e (g x u) := by
  obtain ⟨M,nz,t⟩ := integer_lift A B h w eq
  let Y := (algebraMap ℤ ℚ).mapMatrix M
  let L := (LinearMap.toMatrix b a).symm Y
  have v : LinearMap.toMatrix b a L = Y := (LinearMap.toMatrix b a).apply_symm_apply Y
  have un : IsUnit (LinearMap.toMatrix b a L).det := by
    rw [v,isUnit_iff_ne_zero]
    unfold Y
    rw [← RingHom.map_det]
    exact fun m => nz (IsFractionRing.injective ℤ ℚ (m.trans (map_zero _).symm))
  refine ⟨LinearEquiv.ofIsUnitDet un,fun x u => ?_⟩
  have rel : (f x).toLinearMap.comp L = L.comp (g x).toLinearMap := by
    apply (LinearMap.toMatrix b a).injective
    rw [LinearMap.toMatrix_comp b a a,LinearMap.toMatrix_comp b b a,v,← ea,← eb]
    unfold Y
    rw [← map_mul,← map_mul,t]
  exact DFunLike.congr_fun rel u

end RationalMatch
end

/- MatchSylow -/
section
namespace RationalMatch
open Subgroup
variable {p : ℕ} [Fact p.Prime]
  {X Y K : Type} [Group X] [Group Y] [Group K] [Finite Y] [Finite K]

omit [Fact p.Prime] in
theorem cut_card (H S : Subgroup K) (le : H ≤ S) (a : X →* K) (inS : a.range ≤ S) :
    (H.comap a).index * Nat.card H ≤ Nat.card S := by
  rw [Subgroup.index_comap]
  have pos : H.relIndex S ≠ 0 := Subgroup.index_ne_zero_of_finite
  refine (Nat.mul_le_mul_right _ (Subgroup.relIndex_le_of_le_right inS pos)).trans ?_
  apply le_of_eq
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero
    (Subgroup.index_ne_zero_of_finite (H:=S)))
  rw [← mul_assoc,mul_comm S.index,Subgroup.relIndex_mul_index le,
    H.index_mul_card,S.index_mul_card]

omit [Fact p.Prime] [Finite K] [Finite Y] in
theorem through (f : X →* K) (b : Y →* K) (inj : Function.Injective b)
    (H : Subgroup X) (inside : ∀ x : H, f x ∈ b.range) :
    ∃ u : H →* Y, ∀ x, b (u x) = f x := by
  choose F e using (show ∀ x : H, ∃ y, b y = f x from inside)
  have one : F 1 = 1 := inj (by rw [e,Subgroup.coe_one,map_one,map_one])
  have mul (x y : H) : F (x*y) = F x * F y :=
    inj (by rw [e,map_mul b,e,e,Subgroup.coe_mul,map_mul])
  exact ⟨⟨⟨F,one⟩,mul⟩,e⟩

open scoped Pointwise

theorem match_sylow (a : X →* K) (b : Y →* K) (inj : Function.Injective b)
    (xp : IsPGroup p X) :
    ∃ (w : K) (T : Subgroup X) (u : T →* Y),
      T.index * p^(Nat.card Y).factorization p ≤ p^(Nat.card K).factorization p ∧
      ∀ x : T, b (u x)*w = w*a x := by
  classical
  let P := Classical.arbitrary (Sylow p Y)
  let H := P.toSubgroup.map b
  obtain ⟨S,hs⟩ := (P.isPGroup'.map b).exists_le_sylow
  have hp : IsPGroup p a.range := IsPGroup.of_surjective xp a.rangeRestrict
    a.rangeRestrict_surjective
  obtain ⟨R,hr⟩ := hp.exists_le_sylow
  obtain ⟨w,e⟩ := MulAction.exists_smul_eq K R S
  let f := (MulAut.conj w).toMonoidHom.comp a
  have inc : f.range ≤ S.toSubgroup := by
    rintro _ ⟨x,rfl⟩
    rw [← e]
    exact ⟨a x,hr (show a x ∈ a.range from ⟨x,rfl⟩),rfl⟩
  let T := H.comap f
  have sub : H ≤ b.range := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := through f b inj T (fun t => sub t.property)
  refine ⟨w,T,u,?_,?_⟩
  · have v : Nat.card H = p^(Nat.card Y).factorization p :=
      (Subgroup.card_map_of_injective inj).trans P.card_eq_multiplicity
    rw [← v,← S.card_eq_multiplicity]
    exact cut_card H S.toSubgroup hs f inc
  intro x
  rw [hu]
  change _ * _ * w⁻¹ * w = _
  rw [mul_assoc,inv_mul_cancel,mul_one]

end RationalMatch
end

/- MatchCommon -/
section
namespace RationalMatch
open Module Matrix FreeJordan

theorem reduce_prime {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ≠ p ∧
      ∀ n, padicValNat p (glOrder q n) = mu n p := by
  obtain ⟨q,hq,b,u⟩ := sharp_reduction hp odd
  refine ⟨q,hq,b,?_,u⟩
  intro e
  subst q
  have : Fact p.Prime := ⟨hp⟩
  have d : p^2 ∣ glOrder p 3 := by
    rw [glOrder]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ge := (padicValNat_dvd_iff_le (gl_pos 3).ne').mp d
  rw [u] at ge
  have le : 3/(p-1) ≤ 1 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    change 3 < 2 * (p-1)
    omega
  have a : (3/(p-1)).factorial = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with h|h <;> rw [h] <;> decide
  rw [a,padicValNat_one_right,add_zero] at ge
  omega

variable {n p : ℕ}
    {V U : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    {X : Type} [Group X] [Finite X]

theorem common (hp : p.Prime) (odd : p ≠ 2) (xp : IsPGroup p X)
    (dU : finrank ℚ U = n) (dV : finrank ℚ V = n)
    (a : X →* U ≃ₗ[ℚ] U) (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    ∃ (T : Subgroup X) (e : U ≃ₗ[ℚ] V),
      T.index * p^(Nat.card G).factorization p ≤ p^mu n p ∧
      ∀ x ∈ T, (e.symm.trans ((a x).trans e)) ∈ G := by
  classical
  obtain ⟨q,hq,b,ne,muq⟩ := reduce_prime hp odd
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨A,f,inj,ef⟩ := integral_coordinates dV G
  have : Finite a.range := (Set.finite_range a).to_subtype
  obtain ⟨B,z,_,ez⟩ := integral_coordinates dU a.range
  let F := (red n q).comp f
  let Z := z.comp a.rangeRestrict
  have injF : Function.Injective F := odd_reduction b f inj
  obtain ⟨w,T,u,t,rel⟩ := match_sylow ((red n q).comp Z) F injF xp
  have nf : ¬q ∣ Nat.card T := by
    obtain ⟨k,j⟩ := (xp.to_subgroup T).exists_card_eq
    rw [j]
    exact fun d => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d))
  obtain ⟨e,he⟩ := rational_lift A B (f.comp u) (Z.comp T.subtype)
    (fun y => (u y).val) (fun y => a y.val) (fun y => ef (u y))
    (fun y => ez (a.rangeRestrict y.val)) nf w rel
  refine ⟨T,e,?_,?_⟩
  · rw [gl_card, Nat.factorization_def (glOrder q n) hp,muq] at t
    exact t
  intro x hx
  let y : T := ⟨x,hx⟩
  have eq : e.symm.trans ((a x).trans e) = (u y).val := by
    ext v
    change e (a y.val (e.symm v)) = _
    rw [← he,e.apply_symm_apply]
  rw [eq]
  exact (u y).property

end RationalMatch
end

/- MaskBudget — Moving shortest vectors by independent rotations. -/
section
namespace MaskEstimate
open Module Shortest
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} {ι : Type} {Q : Shell G n} {c : ι → V →ₗ[ℚ] W}

structure Mask (Q : Shell G n) (c : ι → V →ₗ[ℚ] W) where
  op : Module.End ℚ V
  s : Set ι
  self : ∀ x y, Q.B (op x) y = Q.B x (op y)
  on : ∀ i ∈ s, ∀ x, c i (op x) = c i x
  off : ∀ i ∉ s, ∀ x, c i (op x) = 0
  away : ∀ x, (∀ i ∈ s, c i x = 0) → op x = 0

namespace Mask
variable (P T : Mask Q c)

theorem idem (x : V) : P.op (P.op x) = P.op x := by
  have e := P.away (P.op x - x) (by intro i hi;rw [map_sub,P.on i hi,sub_self])
  rw [map_sub,sub_eq_zero] at e
  exact e

theorem residue (x : V) {i : ι} (hi : i ∈ P.s) : c i (x - P.op x) = 0 := by
  rw [map_sub,P.on i hi,sub_self]

noncomputable def cost (x : V) : ℚ := Q.B x (P.op x)

theorem split_self (x : V) :
    Q.B x x = P.cost x + Q.B (x - P.op x) (x - P.op x) := by
  unfold cost
  rw [Q.sub_rule,P.self,P.idem]
  ring

theorem split_cost (x : V) :
    T.cost x = T.cost (P.op x) + T.cost (x - P.op x) := by
  have zero : P.op (T.op (x - P.op x)) = 0 := by
    apply P.away
    intro i hi
    by_cases h : i ∈ T.s
    · rw [T.on i h,P.residue x hi]
    exact T.off i h _
  have z : Q.B (P.op x) (T.op (x - P.op x)) = 0 := by rw [P.self,zero,map_zero]
  have a : Q.B x (T.op (P.op x)) = Q.B (P.op x) (T.op x) := by
    rw [← T.self,Q.symm]
  rw [map_sub,map_sub] at z
  unfold cost
  simp only [map_sub,LinearMap.sub_apply]
  linarith

end Mask
open scoped Classical
variable {α : Type}

theorem budget (A : α → Mask Q c) (t : Finset α) (k : ℕ) (x : V)
    (cap : ∀ i, c i x ≠ 0 → (t.filter (fun a => i ∈ (A a).s)).card ≤ k) :
    ∑ a ∈ t, (A a).cost x ≤ k * Q.B x x := by
  classical
  induction t using Finset.induction_on generalizing k x with
  | empty =>
    rw [Finset.sum_empty]
    by_cases h : x = 0
    · simp [h]
    exact mul_nonneg (by positivity) (Q.positive x h).le
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have less (i : ι) (hi : c i x ≠ 0) :
        (t.filter (fun j => i ∈ (A j).s)).card ≤ k :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ t))).trans (cap i hi)
    by_cases hit : ∃ i ∈ (A a).s, c i x ≠ 0
    · have smaller (i : ι) (hi : i ∈ (A a).s) (ne : c i x ≠ 0) :
          (t.filter (fun j => i ∈ (A j).s)).card + 1 ≤ k := by
        simpa [Finset.filter_insert,hi,ha] using cap i ne
      have pos : 0 < k := by
        obtain ⟨i,hi,ne⟩ := hit
        exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (smaller i hi ne)
      have b := ih (k-1) ((A a).op x) (by
        intro i ni
        by_cases hi : i ∈ (A a).s
        · rw [(A a).on i hi] at ni
          exact Nat.le_sub_one_of_lt (smaller i hi ni)
        exact (ni ((A a).off i hi x)).elim)
      have u := ih k (x - (A a).op x) (by
        intro i ni
        apply less i
        intro eq
        apply ni
        by_cases hi : i ∈ (A a).s
        · exact (A a).residue x hi
        rw [map_sub,eq,(A a).off i hi,sub_self])
      have split : ∑ j ∈ t, (A j).cost x =
          ∑ j ∈ t, (A j).cost ((A a).op x) + ∑ j ∈ t, (A j).cost (x - (A a).op x) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => (A a).split_cost (A j) x
      rw [split,(A a).split_self x]
      rw [Nat.cast_sub pos,Nat.cast_one,(A a).self,(A a).idem] at b
      unfold Mask.cost at *
      linarith only [b,u]
    push Not at hit
    rw [show (A a).cost x = 0 by unfold Mask.cost; rw [(A a).away x hit,map_zero],zero_add]
    exact ih k x less

end MaskEstimate
end

/- MaskWindows -/
section
namespace MaskEstimate
open scoped Classical

theorem windows {ι : Type} (s : Finset ι) (pos : 0 < s.card)
    (k : ℕ) (lo : k ≤ s.card) :
    ∃ (α : Type) (_ : Fintype α) (u : α → Finset ι),
      Fintype.card α = s.card ∧ (∀ a, u a ⊆ s ∧ (u a).card = k) ∧
      ∀ i, (Finset.univ.filter (fun a => i ∈ u a)).card ≤ k := by
  classical
  have : NeZero s.card := ⟨pos.ne'⟩
  let A := ZMod s.card
  have sz : Fintype.card A = s.card := ZMod.card _
  let e : A ≃ ↥s := Fintype.equivOfCardEq (sz.trans (Fintype.card_coe s).symm)
  obtain ⟨j⟩ : Nonempty (Fin k ↪ A) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,sz]; exact lo)
  let t := Finset.univ.map j
  have ct : t.card = k := by simp [t]
  let f (a : A) : A ↪ ι :=
    ((Equiv.addLeft a).trans e).toEmbedding.trans (Function.Embedding.subtype _)
  let u (a : A) := t.map (f a)
  have sub (a : A) : u a ⊆ s := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    exact (e (a+x)).property
  refine ⟨A,inferInstance,u,sz,fun a => ⟨sub a,(by simp [u,ct])⟩,?_⟩
  intro i
  by_cases h : i ∈ s
  · let y := e.symm ⟨i,h⟩
    rw [← ct]
    apply Finset.card_le_card_of_injOn (fun a => y - a)
    · intro a ha
      obtain ⟨x,hx,p⟩ := Finset.mem_map.mp (Finset.mem_filter.mp ha).2
      have eq : y = a+x := e.symm_apply_eq.mpr (Subtype.ext p.symm)
      change y - a ∈ t
      rwa [eq,add_sub_cancel_left]
    intro a _ b _ eq
    exact sub_right_inj.mp eq
  have z : ∀ a, i ∉ u a := fun a hi => h (sub a hi)
  simp [z]

end MaskEstimate
end

/- MaskQuiet -/
section
namespace MaskEstimate
open Module Shortest
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} {ι : Type} {Q : Shell G n} {c : ι → V →ₗ[ℚ] W}
open scoped Classical

theorem quiet {X : Type} (A : X → Mask Q c) {x : V} (hx : x ∈ Q.S)
    (s : Finset ι) (k a : ℕ) (ha : 0 < a) (small : a*k < s.card)
    (demand : ∀ z : X, (∃ i ∈ (A z).s, c i x ≠ 0) → Q.b ≤ (a:ℚ) * (A z).cost x) :
    ∃ u ⊆ s, u.card = k ∧ ∀ z : X,
      (∀ i ∈ (A z).s, c i x ≠ 0 → i ∈ u) → ∀ i ∈ (A z).s, c i x = 0 := by
  classical
  obtain ⟨α,f,u,sz,card,count⟩ := windows s (by omega) k
    ((Nat.le_mul_of_pos_left k ha).trans small.le)
  by_contra! fail
  have pick (b : α) : ∃ z : X, (∀ i ∈ (A z).s, c i x ≠ 0 → i ∈ u b) ∧
      ∃ i ∈ (A z).s, c i x ≠ 0 := fail (u b) (card b).1 (card b).2
  choose z sub ne using pick
  have total := budget (fun b => A (z b)) Finset.univ k x (by
    intro i hi
    refine (Finset.card_le_card ?_).trans (count i)
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub b i (Finset.mem_filter.mp hb).2 hi⟩)
  rw [hx.2] at total
  have bad : (s.card:ℚ) * Q.b ≤ (a*k:ℕ) * Q.b := by
    calc
      _ = ∑ _b : α, Q.b := by simp [sz]
      _ ≤ ∑ b : α, (a:ℚ) * (A (z b)).cost x :=
        Finset.sum_le_sum (fun b _ => demand _ (ne b))
      _ = (a:ℚ) * (∑ b : α, (A (z b)).cost x) := (Finset.mul_sum _ _ _).symm
      _ ≤ (a:ℚ) * (k*Q.b) := mul_le_mul_of_nonneg_left total (by positivity)
      _ = _ := by rw [Nat.cast_mul,mul_assoc]
  exact small.not_ge (by exact_mod_cast le_of_mul_le_mul_right bad Q.pos)

end MaskEstimate
end

/- MaskDetection -/
section
namespace MaskEstimate
open Module Shortest
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} {ι : Type} {Q : Shell G n} {c : ι → V →ₗ[ℚ] W}
open scoped Classical
variable {X : Type}

def Locked (A : X → Mask Q c) : Prop :=
  ∀ i, ∃ x ∈ Q.S, c i x ≠ 0 ∧
    ∀ z : X, (∀ j ∈ (A z).s, c j x ≠ 0 → j = i) → i ∉ (A z).s

def Price (A : X → Mask Q c) (a : ℕ) : Prop :=
  ∀ x ∈ Q.S, ∀ z : X, (∃ i ∈ (A z).s, c i x ≠ 0) → Q.b ≤ (a:ℚ) * (A z).cost x

theorem piece (A : X → Mask Q c) (lock : Locked A) {a : ℕ} (pos : 0 < a)
    (cost : Price A a) {s : Finset ι} (ne : s.Nonempty) :
    ∃ u ⊆ s, ∃ t ⊆ u, 0 < u.card ∧ u.card ≤ 2*a*t.card ∧
      ∀ z : X, (∀ j ∈ (A z).s, j ∈ s) →
        (∀ j ∈ (A z).s, j ∉ u \ t) → ∀ j ∈ (A z).s, j ∉ u := by
  classical
  obtain ⟨i,hi⟩ := ne
  obtain ⟨x,hx,act,locked⟩ := lock i
  let u := s.filter (fun j => c j x ≠ 0)
  have hu : i ∈ u := Finset.mem_filter.mpr ⟨hi,act⟩
  have up := Finset.card_pos.mpr (show u.Nonempty from ⟨_,hu⟩)
  have cover (t : Finset ι) (z : X) (sub : ∀ j ∈ (A z).s, j ∈ s)
      (no : ∀ j ∈ (A z).s, j ∉ u \ t) :
      ∀ j ∈ (A z).s, c j x ≠ 0 → j ∈ t := by
    intro j hj nj
    exact Classical.byContradiction fun h => no j hj (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨sub j hj,nj⟩,h⟩)
  refine ⟨u,Finset.filter_subset _ _,?_⟩
  by_cases small : u.card ≤ a
  · refine ⟨{i},Finset.singleton_subset_iff.mpr hu,up,by simp;omega,?_⟩
    intro z sub no j hj hju
    have f (k : ι) (hk : k ∈ (A z).s) (nk : c k x ≠ 0) : k = i :=
      Finset.mem_singleton.mp (cover _ z sub no k hk nk)
    exact locked z f ((f j hj (Finset.mem_filter.mp hju).2) ▸ hj)
  let k := (u.card-1)/a
  have low : 1 ≤ k := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have less : a*k < u.card := lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)
  have b : u.card-1 < (k+1)*a := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self k)
  obtain ⟨t,sub,sz,ok⟩ := quiet A hx u k a pos less (cost _ hx)
  have b' : u.card ≤ (k+1)*a := by omega
  refine ⟨t,sub,up,by rw [sz]; nlinarith [Nat.le_mul_of_pos_left a low],?_⟩
  intro z sub' no j hj hj'
  exact (Finset.mem_filter.mp hj').2 (ok z (cover _ z sub' no) _ hj)

theorem detect (A : X → Mask Q c) (lock : Locked A) {a : ℕ} (pos : 0 < a)
    (cost : Price A a) (s : Finset ι) :
    ∃ f : Finset ι, f ⊆ s ∧ 2*a*f.card+s.card ≤ 2*a*s.card ∧
      ∀ z : X, (∀ j ∈ (A z).s, j ∈ s) → (∀ j ∈ (A z).s, j ∉ f) → (A z).s = ∅ := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨u,su,t,ut,up,b,h⟩ := piece A lock pos cost ne
      have cs := Finset.card_sdiff_add_card_eq_card su
      have cu := Finset.card_sdiff_add_card_eq_card ut
      have lt : s \ u ⊂ s :=
        ⟨Finset.sdiff_subset,fun ge => by have := Finset.card_le_card ge;omega⟩
      obtain ⟨f,sf,q,d⟩ := ih _ lt
      refine ⟨(u \ t) ∪ f, Finset.union_subset (Finset.sdiff_subset.trans su)
        (sf.trans Finset.sdiff_subset),?_,?_⟩
      · have r := Nat.mul_le_mul_left (2*a) (Finset.card_union_le (u \ t) f)
        have h1 := congrArg (fun j => 2*a*j) cs
        have h2 := congrArg (fun j => 2*a*j) cu
        simp only [mul_add] at h1 h2 r
        omega
      intro z sub no
      have outside := h z sub (fun j hj e => no j hj (Finset.mem_union_left _ e))
      exact d z (fun j hj => Finset.mem_sdiff.mpr ⟨sub j hj,outside j hj⟩)
        (fun j hj e => no j hj (Finset.mem_union_right _ e))
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    exact ⟨∅,by simp,by simp,fun z sub _ =>
      Set.eq_empty_of_forall_notMem (fun j hj => Finset.notMem_empty _ (sub j hj))⟩

end MaskEstimate
end

/- MaskSize -/
section
namespace MaskEstimate
open Module Shortest
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} {ι : Type} {Q : Shell G n} {c : ι → V →ₗ[ℚ] W}
variable {L : Type} [Group L] [Finite L] [Fintype ι]

theorem size (T : Subgroup (ι → L)) (A : T → Mask Q c)
    (supp : ∀ z i, i ∈ (A z).s ↔ z.val i ≠ 1)
    (lock : Locked A) {a : ℕ} (pos : 0 < a) (cost : Price A a) :
    Nat.card T ≤ (Nat.card L)^(((2*a-1)*Fintype.card ι)/(2*a)) := by
  obtain ⟨f,_,bound,det⟩ := detect A lock pos cost Finset.univ
  rw [Finset.card_univ] at bound
  have lim : f.card ≤ ((2*a-1)*Fintype.card ι)/(2*a) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.sub_mul,one_mul,mul_comm f.card]
    omega
  let F : T → (↥f → L) := fun t i => t.val i.val
  have inj : Function.Injective F := by
    intro x y eq
    let z := x⁻¹ * y
    have e (i : ι) (h : i ∈ f) : z.val i = 1 := by
      change (x.val i)⁻¹*y.val i = 1
      exact inv_mul_eq_one.mpr (congrFun eq (⟨i,h⟩ : ↥f))
    have emp := det z (fun j _ => Finset.mem_univ _)
      (fun i hi hf => (supp _ _).mp hi (e i hf))
    apply Subtype.ext
    funext i
    apply inv_mul_eq_one.mp
    change z.val i = 1
    exact Classical.byContradiction fun ne => Set.notMem_empty i (emp ▸ (supp z i).mpr ne)
  refine (Nat.card_le_card_of_injective _ inj).trans ?_
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=↥f),Fintype.card_coe]
  exact Nat.pow_le_pow_right Nat.card_pos lim

end MaskEstimate
end

/- MaskCoordinates -/
section
namespace MaskEstimate
open Module Shortest RationalJordan
variable {V W R : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup R] [Module ℚ R] {ι L : Type} [Group L] {G : Subgroup (V ≃ₗ[ℚ] V)}
  {n : ℕ} {Q : Shell G n}

abbrev Space (ι W R : Type) := (ι → W) × R

def diagonal (ι R : Type) [AddCommGroup R] [Module ℚ R]
    (ρ : L →* W ≃ₗ[ℚ] W) : (ι → L) →* Space ι W R ≃ₗ[ℚ] Space ι W R where
  toFun t := (LinearEquiv.piCongrRight (fun i => ρ (t i))).prodCongr (LinearEquiv.refl ℚ R)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    refine Prod.ext (funext fun i => ?_) rfl
    change ρ 1 (x.1 i) = x.1 i
    rw [map_one];rfl
  map_mul' := by
    intro a b
    apply LinearEquiv.ext
    intro x
    refine Prod.ext (funext fun i => ?_) rfl
    change ρ (a i * b i) (x.1 i) = ρ (a i) (ρ (b i) (x.1 i))
    rw [map_mul];rfl

variable (e : Space ι W R ≃ₗ[ℚ] V) (ρ : L →* W ≃ₗ[ℚ] W)

def place : (ι → L) →* V ≃ₗ[ℚ] V where
  toFun t := e.symm.trans ((diagonal ι R ρ t).trans e)
  map_one' := by rw [map_one];ext x;exact e.apply_symm_apply x
  map_mul' := by
    intro a b
    rw [map_mul]
    apply LinearEquiv.ext
    intro x
    simp only [LinearEquiv.trans_apply,LinearEquiv.mul_apply,e.symm_apply_apply]

def coord (i : ι) : V →ₗ[ℚ] W :=
  (LinearMap.proj i).comp ((LinearMap.fst ℚ (ι → W) R).comp e.symm.toLinearMap)

theorem apply_at (t : ι → L) (x : V) (i : ι) :
    coord e i (place e ρ t x) = ρ (t i) (coord e i x) := by
  change (e.symm (e (diagonal ι R ρ t (e.symm x)))).1 i = _
  rw [e.symm_apply_apply]
  rfl

theorem apply_last (t : ι → L) (x : V) : (e.symm (place e ρ t x)).2 = (e.symm x).2 := by
  change (e.symm (e (diagonal ι R ρ t (e.symm x)))).2 = _
  rw [e.symm_apply_apply]
  rfl

theorem same_on {s t : ι → L} {x : V}
    (h : ∀ i, coord e i x ≠ 0 → s i = t i) : place e ρ s x = place e ρ t x := by
  apply e.symm.injective
  apply Prod.ext
  · funext i
    change coord e i _ = coord e i _
    rw [apply_at,apply_at]
    by_cases z : coord e i x = 0
    · simp [z]
    rw [h i z]
  rw [apply_last,apply_last]

theorem stays {s : ι → L} {x : V} (h : ∀ i, s i ≠ 1 → coord e i x = 0) :
    place e ρ s x = x := by
  have t := same_on e ρ (s:=s) (t:=1) (x:=x)
    (fun i ne => Classical.byContradiction fun hi => ne (h i hi))
  rw [map_one] at t
  exact t

theorem small_span [FiniteDimensional ℚ W] [DecidableEq ι] (i : ι) (l : L) :
    finrank ℚ (moved (place e ρ (Pi.mulSingle i l))) ≤ finrank ℚ W := by
  let j : W →ₗ[ℚ] Space ι W R :=
    { toFun := fun w => (Pi.single i w,0)
      map_add' := by intros;simp [Pi.single_add]
      map_smul' := by
        intro b w
        apply Prod.ext
        · funext k
          by_cases h : k = i
          · subst k;simp
          simp [Pi.single_eq_of_ne h]
        simp }
  let f := e.toLinearMap.comp j
  have le : moved (place e ρ (Pi.mulSingle i l)) ≤ f.range := by
    rintro _ ⟨x,rfl⟩
    let s : ι → L := Pi.mulSingle i l
    change x - place e ρ s x ∈ _
    refine ⟨coord e i (x-place e ρ s x),?_⟩
    apply e.symm.injective
    change e.symm (e (j _)) = _
    rw [e.symm_apply_apply,map_sub e.symm]
    apply Prod.ext
    · funext k
      change (Pi.single i (coord e i (x - place e ρ s x)) : ι → W) k = coord e k x - coord e k (place e ρ s x)
      by_cases h : k = i
      · subst k;rw [Pi.single_eq_same,map_sub]
      rw [Pi.single_eq_of_ne h,apply_at,show s k = 1 by simp [s,h],
        map_one]
      exact (sub_self _).symm
    change (0 : R) = (e.symm x).2 - (e.symm (place e ρ s x)).2
    rw [apply_last,sub_self]
  exact (Submodule.finrank_mono le).trans (LinearMap.finrank_range_le f)

end MaskEstimate
end

/- MaskCosts -/
section
namespace MaskEstimate
open Module Shortest RationalJordan
variable {V W R : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup R] [Module ℚ R] {ι L : Type} [Group L] {G : Subgroup (V ≃ₗ[ℚ] V)}
  {n : ℕ} {Q : Shell G n}
variable (e : Space ι W R ≃ₗ[ℚ] V) (ρ : L →* W ≃ₗ[ℚ] W)
    (T : Subgroup (ι → L)) (Q : Shell G n)

def Angle (a : ℕ) : Prop :=
  ∀ l : L, l ≠ 1 → ∀ w : W, (2:ℚ) • w - (ρ l w + ρ l⁻¹ w) = (a:ℚ) • w

theorem adj (g : G) (x y : V) : Q.B (g.val x) y = Q.B x ((g⁻¹).val y) := by
  have t := Q.inv g x ((g⁻¹).val y)
  rwa [show g.val ((g⁻¹).val y) = y from g.val.apply_symm_apply y] at t

variable {a : ℕ}

noncomputable def turnProjection (a : ℕ) (t : ι → L) : Module.End ℚ V :=
  (a:ℚ)⁻¹ • ((2:ℚ) • LinearMap.id -
    ((place e ρ t).toLinearMap + (place e ρ t⁻¹).toLinearMap))

theorem turn_value (a : ℕ) (t : ι → L) (x : V) :
    turnProjection e ρ a t x =
      (a:ℚ)⁻¹ • ((2:ℚ) • x - (place e ρ t x + place e ρ t⁻¹ x)) := rfl

theorem projection_adjoint (t : ι → L) (mt : place e ρ t ∈ G) (a : ℕ) (x y : V) :
    Q.B (turnProjection e ρ a t x) y = Q.B x (turnProjection e ρ a t y) := by
  let g : G := ⟨place e ρ t,mt⟩
  have one : Q.B (place e ρ t x) y = Q.B x (place e ρ t⁻¹ y) := by
    rw [map_inv];exact adj Q g x y
  have two : Q.B (place e ρ t⁻¹ x) y = Q.B x (place e ρ t y) := by
    rw [map_inv]
    exact (adj Q g⁻¹ x y).trans (by rw [inv_inv])
  simp only [turn_value,map_smul,map_sub,map_add,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,one,two,add_comm]

noncomputable def masks (inside : ∀ t ∈ T, place e ρ t ∈ G) (pos : 0 < a)
    (ang : Angle ρ a) (t : T) : Mask Q (coord e) where
  op := turnProjection e ρ a t.val
  s := {i | t.val i ≠ 1}
  self := projection_adjoint e ρ Q _ (inside _ t.property) _
  on := by
    intro i hi x
    rw [turn_value,map_smul,map_sub,map_add,map_smul,apply_at,apply_at,Pi.inv_apply,
      ang _ hi,inv_smul_smul₀ (by positivity : (a:ℚ) ≠ 0)]
  off := by
    intro i hi x
    have eq : t.val i = 1 := not_not.mp hi
    rw [turn_value,map_smul,map_sub,map_add,map_smul,apply_at,apply_at,Pi.inv_apply,
      eq,inv_one,map_one,two_smul]
    change (a:ℚ)⁻¹ • ((coord e i x + coord e i x) - (coord e i x + coord e i x)) = 0
    rw [sub_self,smul_zero]
  away := by
    intro x h
    rw [turn_value,stays e ρ h,stays e ρ (s:=t.val⁻¹) (by simpa using h),two_smul,
      sub_self,smul_zero]

theorem price (inside : ∀ t ∈ T, place e ρ t ∈ G) (pos : 0 < a)
    (ang : Angle ρ a) :
    Price (masks e ρ T Q inside pos ang) a := by
  intro x hx t hit
  obtain ⟨i,hi,ne⟩ := hit
  let g : G := ⟨place e ρ t.val,inside _ t.property⟩
  have nz : x - g.val x ≠ 0 := by
    intro bad
    have eq : place e ρ t.val x = x := (sub_eq_zero.mp bad).symm
    have f : place e ρ t.val⁻¹ x = x := by
      rw [map_inv]
      exact (place e ρ t.val).symm_apply_eq.mpr eq.symm
    have h := (masks e ρ T Q inside pos ang t).on i hi x
    change coord e i (turnProjection e ρ a t.val x) = _ at h
    rw [turn_value,eq,f,two_smul,sub_self,smul_zero,map_zero] at h
    exact ne h.symm
  have lo := Q.least _ (Q.L.sub_mem hx.1 (Q.stable g x hx.1)) nz
  rw [Q.sub_rule,Q.inv] at lo
  have b : Q.B x (place e ρ t.val⁻¹ x) = Q.B x (g.val x) := by
    rw [map_inv]
    exact (adj Q g x x).symm.trans (Q.symm _ _)
  change Q.b ≤ (a:ℚ) * Q.B x (turnProjection e ρ a t.val x)
  rw [turn_value,map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity : (a:ℚ) ≠ 0),
    one_mul,map_sub,map_smul,smul_eq_mul,map_add,b]
  change Q.b ≤ 2 * Q.B x x - (Q.B x (g.val x) + Q.B x (g.val x))
  linarith

end MaskEstimate
end

/- MaskWitness -/
section
namespace MaskEstimate
open Module Shortest RationalJordan
variable {V W R : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup R] [Module ℚ R] {ι L : Type} [Group L] {G : Subgroup (V ≃ₗ[ℚ] V)}
  {n : ℕ} {Q : Shell G n}
variable (e : Space ι W R ≃ₗ[ℚ] V) (ρ : L →* W ≃ₗ[ℚ] W)
    (T : Subgroup (ι → L)) (Q : Shell G n) [DecidableEq ι] {a : ℕ}

theorem witnesses (inside : ∀ t ∈ T, place e ρ t ∈ G) (pos : 0 < a)
    (ang : Angle ρ a) (eq : G = symmetries Q.S) (l : L)
    (gen : ∀ t : L, t ≠ 1 → t = l ∨ t⁻¹ = l)
    (no : ∀ i, place e ρ (Pi.mulSingle i l) ∉ G) :
    Locked (masks e ρ T Q inside pos ang) := by
  intro i
  let s : ι → L := Pi.mulSingle i l
  obtain ⟨x,hx,out⟩ : ∃ x ∈ Q.S, place e ρ s x ∉ Q.S := by
    by_contra! all
    apply no i
    rw [eq]
    exact symmetry Q.finite all
  have active : coord e i x ≠ 0 := by
    intro z
    have fix : place e ρ s x = x := by
      apply stays
      intro j hj
      by_cases hji : j = i
      · rwa [hji]
      exact (hj (by simp [s,hji])).elim
    exact out (fix.symm ▸ hx)
  refine ⟨x,hx,active,?_⟩
  intro t hit hi
  change t.val i ≠ 1 at hi
  have other (j : ι) (hj : coord e j x ≠ 0) (ne : j ≠ i) : t.val j = 1 :=
    Classical.byContradiction fun bad => ne (hit j bad hj)
  apply out
  rcases gen _ hi with a₁|a₂
  · have t₁ : place e ρ s x = place e ρ t.val x := by
      apply same_on
      intro j hj
      by_cases hji : j = i
      · subst j; simp [s,a₁]
      simp [s,hji,other j hj hji]
    rw [t₁]
    exact Q.act ⟨_,inside _ t.property⟩ hx
  have t₂ : place e ρ s x = place e ρ t.val⁻¹ x := by
    apply same_on
    intro j hj
    by_cases hji : j = i
    · subst j; simp [s,a₂]
    simp [s,hji,other j hj hji]
  rw [t₂]
  exact Q.act ⟨_,inside _ (T.inv_mem t.property)⟩ hx

theorem limit [Finite L] [Fintype ι] [FiniteDimensional ℚ V]
    (inside : ∀ t ∈ T, place e ρ t ∈ G)
    (pos : 0 < a) (ang : Angle ρ a) (mx : Full G) (ir : RootGeometry.Irred G)
    (l : L) (gen : ∀ t : L, t ≠ 1 → t = l ∨ t⁻¹ = l)
    (no : ∀ i, place e ρ (Pi.mulSingle i l) ∉ G)
    (d : 0 < finrank ℚ V) [Finite G] :
    Nat.card T ≤ (Nat.card L)^(((2*a-1)*Fintype.card ι)/(2*a)) := by
  obtain ⟨M⟩ := exists_shell rfl d G
  obtain ⟨x,hx⟩ := M.nonempty
  have eq := full_symmetries G mx ir M.finite ⟨x,hx,M.ne hx⟩ (fun g _ => M.act g)
  exact size T _ (fun _ _ => Iff.rfl)
    (witnesses e ρ T M inside pos ang eq l gen no) pos (price e ρ T M inside pos ang)

end MaskEstimate
end

/- TernaryAction -/
section
namespace MaskEstimate
open Module Shortest RationalJordan

abbrev Trit := Multiplicative (ZMod 3)

abbrev Plane := ℚ × ℚ

def rot : Plane ≃ₗ[ℚ] Plane where
  toFun x := (-x.2,x.1-x.2)
  invFun x := (x.2-x.1,-x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
  map_smul' t x := by ext <;> simp;ring

theorem rot_cube : rot^3 = 1 := by
  apply LinearEquiv.ext
  intro x
  rw [pow_succ,pow_two]
  change rot (rot (rot x)) = x
  ext <;> simp [rot];ring

def turns : Trit →* Plane ≃ₗ[ℚ] Plane where
  toFun z := rot ^ z.toAdd.val
  map_one' := by change rot ^ (0:ℕ) = 1;rw [pow_zero]
  map_mul' x y := by
    change rot ^ (x.toAdd + y.toAdd).val = _
    rw [ZMod.val_add,←pow_eq_pow_mod _ rot_cube,pow_add]

def step3 : Trit := Multiplicative.ofAdd 1

theorem generators (t : Trit) (h : t ≠ 1) : t = step3 ∨ t⁻¹ = step3 := by
  have : ∀ z : Trit, z = 1 ∨ z = step3 ∨ z⁻¹ = step3 := by decide +kernel
  exact (this t).resolve_left h

theorem first_step : turns step3 = rot := by
  change rot ^ (1:ℕ) = rot
  rw [pow_one]

theorem tri_angle : Angle turns 3 := by
  have a (x : Plane) : (2:ℚ) • x - (turns step3 x + turns step3⁻¹ x) = ((3:ℕ):ℚ) • x := by
    rw [map_inv,first_step]
    change (2:ℚ) • x - ((-x.2,x.1-x.2) + (x.2-x.1,-x.1)) = _
    ext <;> simp <;> ring
  intro t h x
  rcases generators t h with e|e
  · rw [e];exact a x
  rw [add_comm (turns t x),←inv_inv t,e]
  exact a x

theorem trits : Nat.card Trit = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

end MaskEstimate
end

/- SquareRank -/
section
namespace RootGeometry
open Module Shortest PrimeMotion RationalJordan FreeJordan BinaryPlane Subgroup
open SongBlocks
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

theorem saturated {p q k m a b : ℕ} [pr : Fact p.Prime] [qr : Fact q.Prime]
    (dim : finrank ℚ V = n) (pos : 0 < n)
    (po : p ≠ 2) (qo : q ≠ 2) (kdim : n = (p-1)*k) (mdim : n = (q-1)*m)
    (pt : ¬ p^a ∣ (n+k-1).factorial) (qt : ¬ q^b ∣ (n+m-1).factorial)
    (dp : p^a ∣ Nat.card G) (dq : q^b ∣ Nat.card G) :
    IsSquare (p^k * q^m) := by
  obtain ⟨x,px,fx⟩ := TraceGap.force_free dim pr.out kdim (Nat.zero_le _)
    (TraceGap.zero_gap pr.out) (by simpa using pt) dp
  obtain ⟨y,py,fy⟩ := TraceGap.force_free dim qr.out mdim (Nat.zero_le _)
    (TraceGap.zero_gap qr.out) (by simpa using qt) dq
  obtain ⟨i,j,u,v,w⟩ := SquareClass.compatible dim pos po qo x y px py fx fy
  have e : i = k := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt pr.out.one_lt) (u.symm.trans kdim)
  have f : j = m := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt qr.out.one_lt) (v.symm.trans mdim)
  rwa [e,f] at w

end RootGeometry
end

/- MaskQuiet7 — The stronger estimate starting at prime seven. -/
section
namespace MaskEstimate
open Module Shortest
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} {ι : Type} {Q : Shell G n} {c : ι → V →ₗ[ℚ] W}
open scoped Classical

theorem quiet7 {X : Type} (A : X → Mask Q c) {x : V} (hx : x ∈ Q.S)
    (s : Finset ι) (k : ℕ) (small : 7*k < 3*s.card)
    (demand : ∀ z : X, (∃ i ∈ (A z).s, c i x ≠ 0) → 3*Q.b ≤ 7 * (A z).cost x) :
    ∃ u ⊆ s, u.card = k ∧ ∀ z : X,
      (∀ i ∈ (A z).s, c i x ≠ 0 → i ∈ u) → ∀ i ∈ (A z).s, c i x = 0 := by
  classical
  obtain ⟨α,f,u,sz,card,count⟩ := windows s (by omega) k
    (by omega)
  by_contra! fail
  have pick (b : α) : ∃ z : X, (∀ i ∈ (A z).s, c i x ≠ 0 → i ∈ u b) ∧
      ∃ i ∈ (A z).s, c i x ≠ 0 := fail (u b) (card b).1 (card b).2
  choose z sub ne using pick
  have total := budget (fun b => A (z b)) Finset.univ k x (by
    intro i hi
    refine (Finset.card_le_card ?_).trans (count i)
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub b i (Finset.mem_filter.mp hb).2 hi⟩)
  rw [hx.2] at total
  have bad : (3*s.card:ℕ) * Q.b ≤ (7*k:ℕ) * Q.b := by
    calc
      _ = ∑ _b : α, 3*Q.b := by simp [sz];ring
      _ ≤ ∑ b : α, (7:ℚ) * (A (z b)).cost x :=
        Finset.sum_le_sum (fun b _ => demand _ (ne b))
      _ = (7:ℚ) * (∑ b : α, (A (z b)).cost x) := (Finset.mul_sum _ _ _).symm
      _ ≤ (7:ℚ) * (k*Q.b) := mul_le_mul_of_nonneg_left total (by positivity)
      _ = _ := by push_cast;ring
  exact small.not_ge (by exact_mod_cast le_of_mul_le_mul_right bad Q.pos)

end MaskEstimate
end

/- MaskQuarter -/
section
namespace MaskEstimate
open Module Shortest
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} {ι : Type} {Q : Shell G n} {c : ι → V →ₗ[ℚ] W}
open scoped Classical
variable {X : Type}

def Price7 (A : X → Mask Q c) : Prop :=
  ∀ x ∈ Q.S, ∀ z : X, (∃ i ∈ (A z).s, c i x ≠ 0) → 3*Q.b ≤ 7 * (A z).cost x

theorem piece4 (A : X → Mask Q c) (lock : Locked A) (cost : Price7 A) {s : Finset ι} (ne : s.Nonempty) :
    ∃ u ⊆ s, ∃ t ⊆ u, 0 < u.card ∧ u.card ≤ 4*t.card ∧
      ∀ z : X, (∀ j ∈ (A z).s, j ∈ s) →
        (∀ j ∈ (A z).s, j ∉ u \ t) → ∀ j ∈ (A z).s, j ∉ u := by
  classical
  obtain ⟨i,hi⟩ := ne
  obtain ⟨x,hx,act,locked⟩ := lock i
  let u := s.filter (fun j => c j x ≠ 0)
  have hu : i ∈ u := Finset.mem_filter.mpr ⟨hi,act⟩
  have up := Finset.card_pos.mpr (show u.Nonempty from ⟨_,hu⟩)
  have cover (t : Finset ι) (z : X) (sub : ∀ j ∈ (A z).s, j ∈ s)
      (no : ∀ j ∈ (A z).s, j ∉ u \ t) :
      ∀ j ∈ (A z).s, c j x ≠ 0 → j ∈ t := by
    intro j hj nj
    exact Classical.byContradiction fun h => no j hj (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨sub j hj,nj⟩,h⟩)
  refine ⟨u,Finset.filter_subset _ _,?_⟩
  by_cases small : u.card ≤ 4
  · refine ⟨{i},Finset.singleton_subset_iff.mpr hu,up,by simp;omega,?_⟩
    intro z sub no j hj hju
    have f (k : ι) (hk : k ∈ (A z).s) (nk : c k x ≠ 0) : k = i :=
      Finset.mem_singleton.mp (cover _ z sub no k hk nk)
    exact locked z f ((f j hj (Finset.mem_filter.mp hju).2) ▸ hj)
  let k := (u.card+3)/4
  have less : 7*k < 3*u.card := by unfold k;omega
  obtain ⟨t,sub,sz,ok⟩ := quiet7 A hx u k less (cost _ hx)
  refine ⟨t,sub,up,by rw [sz];unfold k;omega,?_⟩
  intro z sub' no j hj hj'
  exact (Finset.mem_filter.mp hj').2 (ok z (cover _ z sub' no) _ hj)

theorem detect4 (A : X → Mask Q c) (lock : Locked A) (cost : Price7 A) (s : Finset ι) :
    ∃ f : Finset ι, f ⊆ s ∧ 4*f.card+s.card ≤ 4*s.card ∧
      ∀ z : X, (∀ j ∈ (A z).s, j ∈ s) → (∀ j ∈ (A z).s, j ∉ f) → (A z).s = ∅ := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨u,su,t,ut,up,b,h⟩ := piece4 A lock cost ne
      have cs := Finset.card_sdiff_add_card_eq_card su
      have cu := Finset.card_sdiff_add_card_eq_card ut
      have lt : s \ u ⊂ s :=
        ⟨Finset.sdiff_subset,fun ge => by have := Finset.card_le_card ge;omega⟩
      obtain ⟨f,sf,q,d⟩ := ih _ lt
      refine ⟨(u \ t) ∪ f, Finset.union_subset (Finset.sdiff_subset.trans su)
        (sf.trans Finset.sdiff_subset),?_,?_⟩
      · have r := Nat.mul_le_mul_left (4) (Finset.card_union_le (u \ t) f)
        have h1 := congrArg (fun j => 4*j) cs
        have h2 := congrArg (fun j => 4*j) cu
        simp only [mul_add] at h1 h2 r
        omega
      intro z sub no
      have outside := h z sub (fun j hj e => no j hj (Finset.mem_union_left _ e))
      exact d z (fun j hj => Finset.mem_sdiff.mpr ⟨sub j hj,outside j hj⟩)
        (fun j hj e => no j hj (Finset.mem_union_right _ e))
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    exact ⟨∅,by simp,by simp,fun z sub _ =>
      Set.eq_empty_of_forall_notMem (fun j hj => Finset.notMem_empty _ (sub j hj))⟩

end MaskEstimate
end

/- MaskSize4 -/
section
namespace MaskEstimate
open Module Shortest
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} {ι : Type} {Q : Shell G n} {c : ι → V →ₗ[ℚ] W}
variable {L : Type} [Group L] [Finite L] [Fintype ι]

theorem size4 (T : Subgroup (ι → L)) (A : T → Mask Q c)
    (supp : ∀ z i, i ∈ (A z).s ↔ z.val i ≠ 1)
    (lock : Locked A) (cost : Price7 A) :
    Nat.card T ≤ (Nat.card L)^((3*Fintype.card ι)/4) := by
  obtain ⟨f,_,bound,det⟩ := detect4 A lock cost Finset.univ
  rw [Finset.card_univ] at bound
  have lim : f.card ≤ (3*Fintype.card ι)/4 := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    omega
  let F : T → (↥f → L) := fun t i => t.val i.val
  have inj : Function.Injective F := by
    intro x y eq
    let z := x⁻¹ * y
    have e (i : ι) (h : i ∈ f) : z.val i = 1 := by
      change (x.val i)⁻¹*y.val i = 1
      exact inv_mul_eq_one.mpr (congrFun eq (⟨i,h⟩ : ↥f))
    have emp := det z (fun j _ => Finset.mem_univ _)
      (fun i hi hf => (supp _ _).mp hi (e i hf))
    apply Subtype.ext
    funext i
    apply inv_mul_eq_one.mp
    change z.val i = 1
    exact Classical.byContradiction fun ne => Set.notMem_empty i (emp ▸ (supp z i).mpr ne)
  refine (Nat.card_le_card_of_injective _ inj).trans ?_
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=↥f),Fintype.card_coe]
  exact Nat.pow_le_pow_right Nat.card_pos lim

end MaskEstimate
end

/- CyclicMean -/
section
namespace MaskEstimate
open Module Shortest
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n p : ℕ}

noncomputable def mean (p : ℕ) (g : V ≃ₗ[ℚ] V) : Module.End ℚ V :=
  (p:ℚ)⁻¹ • (∑ k ∈ Finset.range p, (g^k).toLinearMap)

theorem mean_apply (g : V ≃ₗ[ℚ] V) (x : V) :
    mean p g x = (p:ℚ)⁻¹ • ∑ k ∈ Finset.range p, (g^k) x := by
  rw [mean,LinearMap.smul_apply,LinearMap.sum_apply];rfl

theorem mean_fixed (g : V ≃ₗ[ℚ] V) (pow : g^p = 1) (x : V) :
    g (mean p g x) = mean p g x := by
  rw [mean_apply,map_smul,map_sum]
  have e := (Finset.sum_range_succ' (fun k => (g^k) x) p).symm.trans
    (Finset.sum_range_succ _ _)
  rw [pow,pow_zero] at e
  congr 1
  simpa only [pow_succ',LinearEquiv.mul_apply,add_left_inj] using e

theorem mean_of_fixed (g : V ≃ₗ[ℚ] V) (pos : 0 < p) {x : V}
    (fix : g x = x) : mean p g x = x := by
  have e (k : ℕ) : (g^k) x = x := by
    induction k with
    | zero => rw [pow_zero];rfl
    | succ k ih => rw [pow_succ',LinearEquiv.mul_apply,ih,fix]
  rw [mean_apply]
  simp only [e,Finset.sum_const,Finset.card_range,←Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (by positivity : (p:ℚ) ≠ 0)]

theorem mean_right (Q : Shell G n) (g : G) (pos : 0 < p) {x : V}
    (fix : g.val x = x) (y : V) : Q.B x (mean p g.val y) = Q.B x y := by
  have e (k : ℕ) : Q.B x ((g.val^k) y) = Q.B x y := by
    induction k with
    | zero => rw [pow_zero];rfl
    | succ k ih =>
      have a := Q.inv g x ((g.val^k) y)
      rw [fix] at a
      rw [pow_succ',LinearEquiv.mul_apply,a,ih]
  rw [mean_apply,map_smul,map_sum]
  simp only [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (p:ℚ) ≠ 0)]

theorem mean_self (Q : Shell G n) (g : G) (pos : 0 < p) (pow : g.val^p = 1)
    (x y : V) : Q.B (mean p g.val x) y = Q.B x (mean p g.val y) := by
  rw [← mean_right Q g pos (mean_fixed _ pow x),Q.symm,
    mean_right Q g pos (mean_fixed _ pow y),Q.symm]

end MaskEstimate
end

/- MeanCost -/
section
namespace MaskEstimate
open Module Shortest
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n p : ℕ}

theorem orbit_cost (Q : Shell G n) (g : G) (hp : 7 ≤ p)
    {x : V} (hx : x ∈ Q.S)
    (diff : ∀ k, 0 < k → k < p → (g.val^k) x ≠ x) :
    3*Q.b ≤ 7 * Q.B x (x - mean p g.val x) := by
  let f (k : ℕ) := Q.B x x - Q.B x ((g.val^k) x)
  have h (k : ℕ) (hk : k ∈ Finset.range (p-1)) : Q.b ≤ 2*f (k+1) := by
    have ne : x - (g^(k+1)).val x ≠ 0 := sub_ne_zero.mpr
      (diff _ (by omega) (by have := Finset.mem_range.mp hk;omega)).symm
    have low := Q.least _ (Q.L.sub_mem hx.1 (Q.stable (g^(k+1)) x hx.1)) ne
    rw [Q.sub_rule,Q.inv,Subgroup.coe_pow] at low
    unfold f
    linarith
  have tot := Finset.sum_le_sum h
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum] at tot
  have eq : ∑ k ∈ Finset.range (p-1), f (k+1) = ∑ k ∈ Finset.range p, f k := by
    have b := Finset.sum_range_succ' f (p-1)
    have z : f 0 = 0 := by unfold f;rw [pow_zero];exact sub_self _
    rw [Nat.sub_add_cancel (by omega),z,add_zero] at b
    exact b.symm
  rw [eq,Nat.cast_sub (by omega),Nat.cast_one] at tot
  have id : (p:ℚ) * Q.B x (x - mean p g.val x) = ∑ k ∈ Finset.range p, f k := by
    unfold f
    rw [mean_apply,map_sub,map_smul,smul_eq_mul,map_sum,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_sub,
      mul_inv_cancel_left₀ (by positivity : (p:ℚ) ≠ 0)]
  rw [←id] at tot
  have pp : (7:ℚ) ≤ p := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℚ) by positivity)
  linarith only [tot,mul_le_mul_of_nonneg_right pp Q.pos.le]

end MaskEstimate
end

/- FreeSpin -/
section
namespace MaskEstimate
open Module Shortest
variable {V W R : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup R] [Module ℚ R] {ι L : Type} [Group L] {G : Subgroup (V ≃ₗ[ℚ] V)} {n p : ℕ}

def FreeSpin (ρ : L →* W ≃ₗ[ℚ] W) : Prop :=
  ∀ a : L, a ≠ 1 → ∀ x : W, ρ a x = x → x = 0

variable (e : Space ι W R ≃ₗ[ℚ] V) (ρ : L →* W ≃ₗ[ℚ] W)
    (T : Subgroup (ι → L)) (Q : Shell G n)

theorem exponent_spin (ord : Nat.card L = p) (t : ι → L) : place e ρ t ^ p = 1 := by
  rw [←map_pow,←ord]
  have e : t ^ Nat.card L = 1 := by funext i;rw [Pi.pow_apply];exact pow_card_eq_one'
  rw [e,map_one]

noncomputable def cyclic_mask (inside : ∀ t ∈ T, place e ρ t ∈ G)
    (pos : 0 < p) (ord : Nat.card L = p) (free : FreeSpin ρ) (t : T) :
    Mask Q (coord e) where
  op := LinearMap.id - mean p (place e ρ t.val)
  s := {i | t.val i ≠ 1}
  self := by
    intro x y
    let g : G := ⟨place e ρ t.val,inside _ t.property⟩
    change Q.B (x-mean p g.val x) y = Q.B x (y-mean p g.val y)
    rw [map_sub,LinearMap.sub_apply,map_sub,mean_self Q g pos (exponent_spin e ρ ord _)]
  on := by
    intro i hi x
    let g := place e ρ t.val
    have u := congrArg (coord e i) (mean_fixed g (exponent_spin e ρ ord _) x)
    unfold g at u
    rw [apply_at] at u
    change coord e i (x - mean p (place e ρ t.val) x) = _
    rw [map_sub,free _ hi _ u,sub_zero]
  off := by
    intro i hi x
    have fix (k : ℕ) : coord e i ((place e ρ t.val ^ k) x) = coord e i x := by
      rw [←map_pow,apply_at,Pi.pow_apply,show t.val i = 1 from not_not.mp hi,one_pow,map_one]
      rfl
    change coord e i (x - mean p (place e ρ t.val) x) = 0
    rw [map_sub,mean_apply,map_smul,map_sum]
    simp only [fix,Finset.sum_const,Finset.card_range,←Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (by positivity : (p:ℚ) ≠ 0),sub_self]
  away := by
    intro x h
    change x - mean p (place e ρ t.val) x = 0
    rw [mean_of_fixed _ pos (stays e ρ h),sub_self]

end MaskEstimate
end

/- CyclicCost -/
section
namespace MaskEstimate
open Module Shortest Subgroup
variable {V W R : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup R] [Module ℚ R] {ι L : Type} [Group L] {G : Subgroup (V ≃ₗ[ℚ] V)}
  {n p : ℕ} [pr : Fact p.Prime]

theorem power_nonzero (ord : Nat.card L = p) {l : L} (ne : l ≠ 1) {k : ℕ}
    (pos : 0 < k) (small : k < p) : l^k ≠ 1 := by
  intro bad
  have o : orderOf l = p := orderOf_eq_prime_iff.mpr ⟨by rw [←ord];exact pow_card_eq_one',ne⟩
  exact small.not_ge (o ▸ Nat.le_of_dvd pos (orderOf_dvd_of_pow_eq_one bad))

theorem power_reaches [Finite L] (ord : Nat.card L = p) {l : L} (ne : l ≠ 1) (b : L) :
    ∃ k : ℕ, l^k = b := by
  have e : zpowers l = ⊤ := by
    apply eq_top_of_card_eq
    rw [Nat.card_zpowers,ord]
    exact orderOf_eq_prime_iff.mpr ⟨by rw [←ord];exact pow_card_eq_one',ne⟩
  have a : b ∈ zpowers l := e.symm ▸ mem_top _
  exact mem_powers_iff_mem_zpowers.mpr a

variable (e : Space ι W R ≃ₗ[ℚ] V) (ρ : L →* W ≃ₗ[ℚ] W)
    (T : Subgroup (ι → L)) (Q : Shell G n)

theorem cyclic_price (inside : ∀ t ∈ T, place e ρ t ∈ G)
    (hp : 7 ≤ p) (ord : Nat.card L = p) (free : FreeSpin ρ) :
    Price7 (cyclic_mask e ρ T Q inside (by omega : 0 < p) ord free) := by
  intro x hx t hit
  obtain ⟨i,hi,ne⟩ := hit
  let g : G := ⟨place e ρ t.val, inside _ t.property⟩
  refine orbit_cost Q g hp hx ?_
  intro k pos small e'
  have h := congrArg (coord e i) e'
  change coord e i ((place e ρ t.val ^ k) x) = coord e i x at h
  rw [←map_pow,apply_at,Pi.pow_apply] at h
  exact ne (free _ (power_nonzero ord hi pos small) _ h)

end MaskEstimate
end

/- SpinWitness -/
section
namespace MaskEstimate
open Module Shortest RationalJordan
variable {V W R : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup R] [Module ℚ R] {ι L : Type} [Group L] {G : Subgroup (V ≃ₗ[ℚ] V)}
  {n : ℕ} {Q : Shell G n}
variable (e : Space ι W R ≃ₗ[ℚ] V) (ρ : L →* W ≃ₗ[ℚ] W)
    (T : Subgroup (ι → L)) (Q : Shell G n) [DecidableEq ι] {p : ℕ} [Fact p.Prime] [Finite L]

theorem spin_witnesses (inside : ∀ t ∈ T, place e ρ t ∈ G) (pos : 0 < p)
    (ord : Nat.card L = p) (free : FreeSpin ρ) (eq : G = symmetries Q.S) (l : L)
    (no : ∀ i, place e ρ (Pi.mulSingle i l) ∉ G) :
    Locked (cyclic_mask e ρ T Q inside pos ord free) := by
  intro i
  let s : ι → L := Pi.mulSingle i l
  obtain ⟨x,hx,out⟩ : ∃ x ∈ Q.S, place e ρ s x ∉ Q.S := by
    by_contra! all
    apply no i
    rw [eq]
    exact symmetry Q.finite all
  have active : coord e i x ≠ 0 := by
    intro z
    have fix : place e ρ s x = x := by
      apply stays
      intro j hj
      by_cases hji : j = i
      · rwa [hji]
      exact (hj (by simp [s,hji])).elim
    exact out (fix.symm ▸ hx)
  refine ⟨x,hx,active,?_⟩
  intro t hit hi
  change t.val i ≠ 1 at hi
  have other (j : ι) (hj : coord e j x ≠ 0) (ne : j ≠ i) : t.val j = 1 :=
    Classical.byContradiction fun bad => ne (hit j bad hj)
  apply out
  obtain ⟨k,hk⟩ := power_reaches ord hi l
  have w : place e ρ s x = place e ρ (t.val^k) x := by
    apply same_on
    intro j hj
    by_cases hji : j = i
    · subst j; simp [s,hk]
    simp [s,hji,other j hj hji]
  rw [w]
  exact Q.act ⟨_,inside _ (T.pow_mem t.property k)⟩ hx

theorem spin_limit [Fintype ι] [FiniteDimensional ℚ V]
    (inside : ∀ t ∈ T, place e ρ t ∈ G)
    (pos : 7 ≤ p) (ord : Nat.card L = p) (free : FreeSpin ρ) (mx : Full G) (ir : RootGeometry.Irred G)
    (l : L)
    (no : ∀ i, place e ρ (Pi.mulSingle i l) ∉ G)
    (d : 0 < finrank ℚ V) [Finite G] :
    Nat.card T ≤ (Nat.card L)^((3*Fintype.card ι)/4) := by
  obtain ⟨M⟩ := exists_shell rfl d G
  obtain ⟨x,hx⟩ := M.nonempty
  have eq := full_symmetries G mx ir M.finite ⟨x,hx,M.ne hx⟩ (fun g _ => M.act g)
  exact size4 T _ (fun _ _ => Iff.rfl)
    (spin_witnesses e ρ T M inside (by omega) ord free eq l no) (cyclic_price e ρ T M inside pos ord free)

end MaskEstimate
end

/- CyclotomicSpin -/
section
namespace MaskEstimate
open Module IsCyclotomicExtension
variable {p : ℕ} {K : Type} [Field K] [CharZero K]

noncomputable def roots_action (p : ℕ) (K : Type) [Field K] [CharZero K] :
    rootsOfUnity p K →* K ≃ₗ[ℚ] K where
  toFun a := (LinearEquiv.smulOfUnit (M:=K) a.val).restrictScalars ℚ
  map_one' := by
    ext x
    change (1:K)*x = x
    exact one_mul _
  map_mul' a b := by
    ext x
    change (a.val.val*b.val.val)*x = a.val.val*(b.val.val*x)
    exact mul_assoc _ _ _

theorem free_roots (p : ℕ) (K : Type) [Field K] [CharZero K] :
    FreeSpin (roots_action p K) := by
  intro a ne x eq
  by_contra nz
  apply ne
  apply Subtype.ext
  apply Units.ext
  exact mul_right_cancel₀ nz (eq.trans (one_mul x).symm)

theorem cyclotomic_spin (p : ℕ) [pr : Fact p.Prime] :
    ∃ (L W : Type) (_ : CommGroup L) (_ : Finite L) (_ : AddCommGroup W) (_ : Module ℚ W)
      (_ : FiniteDimensional ℚ W) (ρ : L →* W ≃ₗ[ℚ] W),
      Nat.card L = p ∧ finrank ℚ W = p-1 ∧ FreeSpin ρ := by
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have card := (zeta_spec p ℚ K).card_rootsOfUnity
  have hfin := Nat.finite_of_card_ne_zero (card.trans_ne pr.out.ne_zero)
  exact ⟨rootsOfUnity p K,K,inferInstance,hfin,inferInstance,inferInstance,inferInstance,
    roots_action p K,card,(IsCyclotomicExtension.Rat.finrank p K).trans
      (Nat.totient_prime pr.out),free_roots _ _⟩

end MaskEstimate
end

/- QuarterSaving -/
section
namespace MaskEstimate
open Module Shortest RationalJordan FreeJordan
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n p : ℕ} [pr : Fact p.Prime]

def NoSingle (G : Subgroup (V ≃ₗ[ℚ] V)) (p : ℕ) : Prop :=
  ∀ g : G, g^p = 1 → g ≠ 1 → p-1 < finrank ℚ (moved g.val)

omit [Finite G] [FiniteDimensional ℚ V] [Fact p.Prime] in
theorem forbid {W R L ι : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [AddCommGroup R] [Module ℚ R] [Group L] [DecidableEq ι]
    (e : Space ι W R ≃ₗ[ℚ] V) (ρ : L →* W ≃ₗ[ℚ] W)
    (ord : Nat.card L = p) (dim : finrank ℚ W = p-1)
    (free : FreeSpin ρ) (no : NoSingle G p) (pos : 1 < p) {l : L} (ne : l ≠ 1)
    (i : ι) : place e ρ (Pi.mulSingle i l) ∉ G := by
  intro mem
  let s : ι → L := Pi.mulSingle i l
  let g : G := ⟨place e ρ s,mem⟩
  have c : g^p = 1 := Subtype.ext (exponent_spin e ρ ord s)
  have ng : g ≠ 1 := by
    intro unit
    have : Nontrivial W := finrank_pos_iff.mp (by omega : 0 < finrank ℚ W)
    obtain ⟨v,nv⟩ := exists_ne (0:W)
    let w : Space ι W R := (fun _ => v,0)
    have f : place e ρ s (e w) = e w :=
      congrArg (fun h : G => h.val (e w)) unit
    have u := apply_at e ρ s (e w) i
    have a : coord e i (e w) = v := by
      change (e.symm (e w)).1 i = _
      rw [e.symm_apply_apply]
    rw [f,a,show s i = l by simp [s]] at u
    exact nv (free _ ne _ u.symm)
  exact (no g c ng).not_ge ((small_span e ρ i l).trans_eq dim)

theorem prime_saving (d : finrank ℚ V = n) (lo : 0 < n) (mx : Full G)
    (ir : RootGeometry.Irred G) (hp : 7 ≤ p) (no : NoSingle G p) :
    (Nat.card G).factorization p + ((n/(p-1)+3)/4) ≤ mu n p := by
  obtain ⟨L,W,_,_,_,_,_,ρ,ord,dim,free⟩ := cyclotomic_spin p
  let m := n/(p-1)
  let D := Fin (n%(p-1)) → ℚ
  let X := Fin m → L
  have count : Nat.card X = p ^ m := by rw [Nat.card_fun,ord,Nat.card_fin]
  have dep : finrank ℚ (Space (Fin m) W D) = n := by
    simp [Space,D,Module.finrank_prod,Module.finrank_pi_fintype,dim,m]
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  obtain ⟨T,e,b,sub⟩ := RationalMatch.common pr.out (by omega)
    (IsPGroup.of_card count) dep d (diagonal (Fin m) D ρ) G
  have : Nontrivial L := Finite.one_lt_card_iff_nontrivial.mp (by rw [ord];omega)
  obtain ⟨l,nl⟩ := exists_ne (1:L)
  have small := spin_limit e ρ T sub hp ord free mx ir l
    (forbid e ρ ord dim free no (by omega) nl) (d.symm ▸ lo)
  rw [ord,Fintype.card_fin] at small
  have le : p ^ (m + (Nat.card G).factorization p) ≤ p ^ (mu n p + (3*m)/4) := by
    rw [pow_add,pow_add,←count,←T.index_mul_card,mul_right_comm]
    exact Nat.mul_le_mul b small
  have u := (Nat.pow_le_pow_iff_right pr.out.one_lt).mp le
  dsimp [m] at u
  omega

end MaskEstimate
end

/- MotionNineteen -/
section
namespace MaskEstimate
open Module Shortest PrimeMotion RationalJordan
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem nineteen_motion (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : Full G) (ir : RootGeometry.Irred G) : NoSingle G 19 := by
  have pr : Fact (Nat.Prime 19) := ⟨by decide⟩
  intro g pg ng
  by_contra! small
  obtain ⟨v,nv⟩ : ∃ v : V, v ≠ g.val v := by
    by_contra! all
    exact ng (Subtype.ext (LinearEquiv.ext (fun v => (all v).symm)))
  have : Nontrivial (moved g.val) :=
    ⟨⟨_,moved_mem g.val v⟩,0,fun h => sub_ne_zero.mpr nv (congrArg Subtype.val h)⟩
  have pow : g.val^19 = 1 := congrArg G.subtype pg
  let K := CyclotomicField 19 ℚ
  have : IsCyclotomicExtension {19} ℚ K := CyclotomicField.isCyclotomicExtension 19 ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {19} ℚ K
  obtain ⟨ρ,_⟩ := field_representation pow (IsCyclotomicExtension.zeta_spec 19 ℚ K)
  have d : finrank ℚ K = 18 := (IsCyclotomicExtension.Rat.finrank 19 K).trans
    (Nat.totient_prime pr.out)
  have size : finrank ℚ (moved g.val) = 18 := by
    have b := single_copy ρ (by omega)
    omega
  have dim := (moved g.val).finrank_le
  obtain ⟨Q⟩ := exists_shell rfl (by omega : 0 < finrank ℚ V) G
  obtain ⟨L,_,full,stable,proj,lift,_⟩ := projected Q ir g
  obtain ⟨T,sq,act,anti⟩ := automatic_reversal (K:=K) g.val pow size L stable
  exact no_reversing Q g (by decide : 19 ≠ 2) pow size
    (fun d u => by rw [show d = 18 by omega];exact rev_18)
    det mx ir L full stable proj lift T sq act anti

end MaskEstimate
end

/- DetTernary -/
section
namespace MaskEstimate
open Module Shortest RationalJordan FreeJordan Coupled LowRank PrimeMotion
variable {V R : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup R] [Module ℚ R] {ι : Type} [DecidableEq ι]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

theorem trit_free : FreeSpin turns := by
  intro t ne x h
  have g : turns t⁻¹ x = x := by rw [map_inv];exact (turns t).symm_apply_eq.mpr h.symm
  have u := tri_angle t ne x
  rw [h,g,two_smul,sub_self] at u
  exact (smul_eq_zero.mp u.symm).resolve_left (by norm_num)

theorem det_three (d : finrank ℚ V = n) (lo : 0 < n) (mx : Full G)
    (ir : RootGeometry.Irred G) (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    (Nat.card G).factorization 3 + ((n/2+5)/6) ≤ mu n 3 := by
  let m := n/2
  let D := Fin (n%2) → ℚ
  let X := Fin m → Trit
  have count : Nat.card X = 3 ^ m := by rw [Nat.card_fun,trits,Nat.card_fin]
  have dep : finrank ℚ (Space (Fin m) Plane D) = n := by
    simp [Space,D,Plane,Module.finrank_prod,Module.finrank_pi_fintype,m]
    omega
  obtain ⟨T,e,b,sub⟩ := RationalMatch.common Nat.prime_three (by decide)
    (IsPGroup.of_card count) dep d (diagonal (Fin m) D turns) G
  have small := limit e turns T sub (by decide : 0 < 3) tri_angle mx ir step3
    generators (forbid e turns trits (by simp [Plane,Module.finrank_prod]) trit_free
      (fun g p h => no_third_plane G det mx ir g p h) (by decide) (by decide +kernel : step3 ≠ 1)) (d.symm ▸ lo)
  rw [trits,Fintype.card_fin] at small
  have le : 3 ^ (m + (Nat.card G).factorization 3) ≤ 3 ^ (mu n 3 + (5*m)/6) := by
    rw [pow_add,pow_add,←count,←T.index_mul_card,mul_right_comm]
    exact Nat.mul_le_mul b small
  have u := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp le
  dsimp [m] at u
  omega

end MaskEstimate
end

/- FiveSavings — Combine the five prime-power improvements. -/
section
namespace DirectOrder
open Module Shortest PrimeMotion FreeJordan Paired MaskEstimate RationalJordan

def gain (n : ℕ) : ℕ :=
  2^(n/2) * 3^((n/2+5)/6) * 7^((n/6+3)/4) * 11^((n/10+3)/4) * 19^((n/18+3)/4)

theorem gain_pos (n : ℕ) : 0 < gain n := by unfold gain;positivity

theorem gain_value (n p : ℕ) :
    (gain n).factorization p =
      (if p=2 then n/2 else 0) + (if p=3 then (n/2+5)/6 else 0) +
      (if p=7 then (n/6+3)/4 else 0) + (if p=11 then (n/10+3)/4 else 0) +
      (if p=19 then (n/18+3)/4 else 0) := by
  unfold gain
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply,Nat.factorization_pow,Nat.prime_two.factorization,
    Nat.prime_three.factorization,Nat.prime_seven.factorization,Nat.prime_eleven.factorization,
    (show Nat.Prime 19 by decide).factorization,Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul]
  simp [eq_comm]

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

theorem prime_bounds (dim : finrank ℚ V = n) (lo : 0 < n)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) (mx : Full G) (ir : RootGeometry.Irred G)
    (p : ℕ) (pr : p.Prime) :
    (gain n * Nat.card G).factorization p ≤ mu n p := by
  rw [Nat.factorization_mul (gain_pos _).ne' Nat.card_pos.ne',Finsupp.add_apply,
    gain_value,add_comm]
  by_cases h2 : p = 2
  · subst p
    rw [←extra_two]
    simp
    have b := two_part dim lo (Coupled.avoid det mx ir)
    omega
  by_cases h3 : p = 3
  · subst p
    simpa using det_three dim lo mx ir det
  by_cases h7 : p = 7
  · subst p
    have f : Fact (Nat.Prime 7) := ⟨pr⟩
    have : NoSingle G 7 := fun g o h => lt_of_lt_of_le (by decide) (seven_motion det mx ir g o h)
    simpa using prime_saving dim lo mx ir (by decide : 7 ≤ 7) this
  by_cases h11 : p = 11
  · subst p
    have f : Fact (Nat.Prime 11) := ⟨pr⟩
    have : NoSingle G 11 := fun g o h => lt_of_lt_of_le (by decide) (eleven_motion det mx ir g o h)
    simpa using prime_saving dim lo mx ir (by decide : 7 ≤ 11) this
  by_cases h19 : p = 19
  · subst p
    have : Fact (Nat.Prime 19) := ⟨pr⟩
    simpa using prime_saving dim lo mx ir (by decide : 7 ≤ 19) (nineteen_motion det mx ir)
  simpa only [if_neg h2,if_neg h3,if_neg h7,if_neg h11,if_neg h19,add_zero] using minkowski dim lo G pr

end DirectOrder
end

/- AbsorbPrime -/
section
namespace DirectOrder
open FreeJordan TraceGap

def Fits (n x : ℕ) : Prop := ∀ p : ℕ, p.Prime → x.factorization p ≤ mu n p

theorem Fits.absorb {n x t p a : ℕ} (bound : Fits n (t*x))
    (xt : 0 < x) (pos : 0 < t) (pr : p.Prime) (ne : ¬p^a ∣ x)
    (spare : t.factorization p + a ≤ mu n p) : Fits n (p*t*x) := by
  intro q hq
  rw [mul_assoc,Nat.factorization_mul pr.ne_zero (Nat.mul_pos pos xt).ne',Finsupp.add_apply,
    pr.factorization,Finsupp.single_apply]
  by_cases eq : p = q
  · subst q
    rw [if_pos rfl,Nat.factorization_mul pos.ne' xt.ne', Finsupp.add_apply]
    have low : x.factorization p < a := by
      by_contra! e
      have : Fact p.Prime := ⟨pr⟩
      rw [Nat.factorization_def _ pr] at e
      exact ne ((padicValNat_dvd_iff_le xt.ne').mpr e)
    omega
  rw [if_neg eq,zero_add]
  exact bound q hq

theorem Fits.finish {n x t : ℕ} (bound : Fits n (t*x)) (pos : 0 < t) (xt : 0 < x)
    (hi : n ≤ 286) (ok : 2 * fast n ≤ t * (2^n * n.factorial)) :
    2*x ≤ 2^n * n.factorial := by
  have d := assembly (Nat.mul_pos pos xt) bound
  have b := (Nat.le_of_dvd (positive _) d).trans (fast_bound hi)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 2 b).trans ok

end DirectOrder
end

/- SquareBonus -/
section
namespace DirectOrder
open FreeJordan TraceGap Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n p q k j : ℕ}

theorem conflict [Fact p.Prime] [Fact q.Prime] (dim : finrank ℚ V = n) (lo : 0 < n)
    (po : p ≠ 2) (qo : q ≠ 2) (pk : n = (p-1)*k) (qj : n = (q-1)*j)
    (a : ¬p^k ∣ (n+k-1).factorial) (b : ¬q^j ∣ (n+j-1).factorial)
    (u : ¬ IsSquare (p^k * q^j)) (x : p^k ∣ Nat.card G) :
    ¬q^j ∣ Nat.card G := by
  intro y
  exact u (RootGeometry.saturated dim lo po qo pk qj a b x y)

theorem Fits.fall {x t : ℕ} (h : Fits n (t*x)) (px : 0 < x) (pt : 0 < t)
    [pr : Fact p.Prime] (pk : n = (p-1)*k) (prime_to : ¬p ∣ t)
    (loss : ¬p^k ∣ x) : Fits n (p*t*x) := by
  apply h.absorb px pt pr.out loss
  rw [Nat.factorization_eq_zero_of_not_dvd prime_to,zero_add,mu,pk,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt pr.out.one_lt)]
  exact Nat.le_add_right _ _

theorem pair_test [Fact p.Prime] [Fact q.Prime]
    (dim : finrank ℚ V = n) (lo : 0 < n) (hi : n ≤ 286)
    (h : Fits n (gain n * Nat.card G))
    (po : p ≠ 2) (qo : q ≠ 2) (pk : n = (p-1)*k) (qj : n = (q-1)*j)
    (a : ¬p^k ∣ (n+k-1).factorial) (b : ¬q^j ∣ (n+j-1).factorial)
    (u : ¬ IsSquare (p^k * q^j)) (np : ¬p ∣ gain n) (nq : ¬q ∣ gain n)
    (ok : 2 * fast n ≤ (min p q * gain n) * (2^n * n.factorial)) :
    2 * Nat.card G ≤ 2^n * n.factorial := by
  have fit (r : ℕ) (lr : min p q ≤ r) (ab : Fits n (r*gain n*Nat.card G)) :
      2 * Nat.card G ≤ 2^n * n.factorial := by
    have lp : 0 < p := (Fact.out : Nat.Prime p).pos
    have lq : 0 < q := (Fact.out : Nat.Prime q).pos
    exact ab.finish (Nat.mul_pos (by omega) (gain_pos _)) Nat.card_pos hi
      (ok.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lr)))
  by_cases x : p^k ∣ Nat.card G
  · exact fit q (min_le_right _ _) (h.fall Nat.card_pos (gain_pos _) qj nq
      (conflict dim lo po qo pk qj a b u x))
  exact fit p (min_le_left _ _) (h.fall Nat.card_pos (gain_pos _) pk np x)

end DirectOrder
end

/- FourExceptions — Square class conflicts at ranks 48, 60, 84 and 180. -/
section
namespace DirectOrder
open Module FreeJordan TraceGap
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem bound48 (dim : finrank ℚ V = 48) (h : Fits 48 (gain 48 * Nat.card G)) :
    2 * Nat.card G ≤ 2^48 * Nat.factorial 48 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact pair_test (p:=13) (q:=17) (k:=4) (j:=3) dim (by decide) (by decide) h
    (by decide) (by decide) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem bound60 (dim : finrank ℚ V = 60) (h : Fits 60 (gain 60 * Nat.card G)) :
    2 * Nat.card G ≤ 2^60 * Nat.factorial 60 := by
  have : Fact (Nat.Prime 61) := ⟨by decide⟩
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact pair_test (p:=61) (q:=31) (k:=1) (j:=2) dim (by decide) (by decide) h
    (by decide) (by decide) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem bound84 (dim : finrank ℚ V = 84) (h : Fits 84 (gain 84 * Nat.card G)) :
    2 * Nat.card G ≤ 2^84 * Nat.factorial 84 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  exact pair_test (p:=29) (q:=43) (k:=3) (j:=2) dim (by decide) (by decide) h
    (by decide) (by decide) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem bound180 (dim : finrank ℚ V = 180) (h : Fits 180 (gain 180 * Nat.card G)) :
    2 * Nat.card G ≤ 2^180 * Nat.factorial 180 := by
  have : Fact (Nat.Prime 181) := ⟨by decide⟩
  have : Fact (Nat.Prime 61) := ⟨by decide⟩
  exact pair_test (p:=181) (q:=61) (k:=1) (j:=3) dim (by decide) (by decide) h
    (by decide) (by decide) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end DirectOrder
end

/- ThreePrimes72 — Rank 72 needs a simultaneous conflict at three primes. -/
section
namespace DirectOrder
open Module FreeJordan TraceGap
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem bound72 (dim : finrank ℚ V = 72) (h : Fits 72 (gain 72 * Nat.card G)) :
    2 * Nat.card G ≤ 2^72 * Nat.factorial 72 := by
  have : Fact (Nat.Prime 73) := ⟨by decide⟩
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  by_cases dv : 73^1 ∣ Nat.card G
  · have a := conflict (p:=73) (q:=37) (k:=1) (j:=2) dim (by decide) (by decide)
      (by decide) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) dv
    have b := conflict (p:=73) (q:=13) (k:=1) (j:=6) dim (by decide) (by decide)
      (by decide) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) dv
    have j := h.fall Nat.card_pos (gain_pos _) rfl (by decide +kernel) a
    have k := j.fall Nat.card_pos (by decide +kernel) rfl (by decide +kernel) b
    exact k.finish (by decide +kernel) Nat.card_pos (by decide) (by decide +kernel)
  have k := h.fall Nat.card_pos (gain_pos _) rfl (by decide +kernel) dv
  exact k.finish (by decide +kernel) Nat.card_pos (by decide) (by decide +kernel)

end DirectOrder
end

/- UniformSmall — The discriminants in dimensions four and twelve. -/
section
namespace DirectOrder
open Module FreeJordan TraceGap Shortest
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem bound4 (dim : finrank ℚ V = 4) (h : Fits 4 (gain 4 * Nat.card G))
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : RationalJordan.Full G) (ir : RootGeometry.Irred G) :
    2 * Nat.card G ≤ 2^4 * Nat.factorial 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  by_cases t : 3^1 ∣ Nat.card G
  · have e : ¬ 5^1 ∣ Nat.card G := by
      intro f
      have gap : PrimeGap G 3 3 := motion_gap Nat.prime_three (fun g pg ng =>
        Paired.third_gap g pg (no_third_plane G det mx ir g pg ng))
      obtain ⟨g,pg,fg⟩ := force_free dim Nat.prime_three (k:=2) rfl (by decide)
        gap (by decide +kernel) t
      obtain ⟨u,pu,fu⟩ := force_free dim Nat.prime_five (k:=1) rfl (by decide)
        (zero_gap Nat.prime_five) (by decide +kernel) f
      obtain ⟨i,j,ei,ej,s⟩ := SquareClass.compatible dim (by decide) (by decide) (by decide)
        g u pg pu fg fu
      rw [show i = 2 by omega,show j = 1 by omega] at s
      exact (by decide +kernel : ¬ IsSquare (3^2 * 5^1 : ℕ)) s
    exact (h.fall (p:=5) (k:=1) Nat.card_pos (gain_pos _) rfl (by decide +kernel) e).finish
      (by decide) Nat.card_pos (by decide) (by decide +kernel)
  exact (h.absorb Nat.card_pos (gain_pos _) Nat.prime_three t
    (by decide +kernel)).finish (by decide) Nat.card_pos (by decide) (by decide +kernel)

theorem bound12 (dim : finrank ℚ V = 12) (h : Fits 12 (gain 12 * Nat.card G)) :
    2 * Nat.card G ≤ 2^12 * Nat.factorial 12 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact pair_test (p:=5) (q:=13) (k:=3) (j:=1) dim (by decide) (by decide) h
    (by decide) (by decide) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end DirectOrder
end

/- UniformTable -/
section
namespace DirectOrder
open Module FreeJordan TraceGap
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

def test_degree (m : ℕ) : Bool :=
  decide (m = 0 ∨ 2*m = 4 ∨ 2*m = 12 ∨ 2*m = 48 ∨ 2*m = 60 ∨ 2*m = 72 ∨ 2*m = 84 ∨ 2*m = 180 ∨
    2 * fast (2*m) ≤ gain (2*m) * (2^(2*m) * (2*m).factorial))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 24000 in
theorem uniform_table : (List.range 144).all test_degree = true := by decide +kernel

theorem short_range {n : ℕ} (dim : finrank ℚ V = n) (ev : Even n) (lo : 0 < n)
    (hi : n ≤ 286) (h : Fits n (gain n * Nat.card G))
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : RationalJordan.Full G) (ir : RootGeometry.Irred G) :
    2 * Nat.card G ≤ 2^n * n.factorial := by
  obtain ⟨m,hm⟩ := ev
  rw [←two_mul] at hm
  have t := List.all_eq_true.mp uniform_table m (List.mem_range.mpr (by omega))
  unfold test_degree at t
  rw [←hm,decide_eq_true_eq] at t
  rcases t with l|rfl|rfl|rfl|rfl|rfl|rfl|rfl|t
  · omega
  · exact bound4 dim h det mx ir
  · exact bound12 dim h
  · exact bound48 dim h
  · exact bound60 dim h
  · exact bound72 dim h
  · exact bound84 dim h
  · exact bound180 dim h
  exact h.finish (gain_pos _) Nat.card_pos hi t

end DirectOrder
end

/- ExcessStep — Estimate the excess over n! by disjoint intervals. -/
section
namespace DirectOrder
open FreeJordan TraceGap

def excess (n p : ℕ) := mu n p - n.factorial.factorization p

theorem excess_zero {n p : ℕ} (hp : p.Prime) (h : n < p-1) : excess n p = 0 := by
  rw [excess,←cutoff n hp,Nat.div_eq_of_lt h,add_zero,Nat.sub_self]

theorem mu_step (n : ℕ) {p : ℕ} (hp : p.Prime) :
    mu n p = n/(p-1) + (n/(p-1)).factorial.factorization p := by
  rw [←cutoff n hp,factorial_step _ hp,div_cutoff _ hp]

theorem excess_step (n : ℕ) {p : ℕ} (hp : p.Prime) :
    excess n p = n/(p-1) - n/p + excess (n/p) p := by
  have le : n/p ≤ n/(p-1) := Nat.div_le_div_left (Nat.sub_le _ _) (Nat.sub_pos_of_lt hp.one_lt)
  have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial le) p
  have e : mu (n/p) p = (n/(p-1)).factorial.factorization p := by
    rw [mu_step _ hp,factorial_step (n/(p-1)) hp,
      Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm p]
  rw [excess,excess,mu_step n hp,factorial_step n hp,e]
  omega

end DirectOrder
end

/- PowerPrice -/
section
namespace DirectOrder
open Finset

theorem power_factorial (m : ℕ) : m^m ≤ 3^m * m.factorial := by
  have h := Real.pow_div_factorial_le_exp (m:ℝ) (by positivity) m
  have e : Real.exp (m:ℝ) ≤ 3^m := by
    rw [←mul_one (m:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le m
  have r := (div_le_iff₀ (by positivity : (0:ℝ) < (m.factorial:ℝ))).mp (h.trans e)
  exact_mod_cast r

theorem power_majorant {J m : ℕ} (hm : m = J/126) : (J+m)^m ≤ 512^m * m.factorial := by
  by_cases small : m ≤ 2
  · exact (Nat.pow_le_pow_left (by omega : J+m ≤ 512) m).trans
      (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^m)
  calc
    _ = (3*(J+m))^m := (mul_pow _ _ _).symm
    _ ≤ (512*m)^m := Nat.pow_le_pow_left (by omega) _
    _ = 512^m * m^m := mul_pow _ _ _
    _ ≤ 512^m * (3^m * m.factorial) := Nat.mul_le_mul_left _ (power_factorial _)
    _ = _ := mul_left_comm _ _ _

theorem price_bound (J : ℕ) :
    ∏ i ∈ range (J/126), ((J+J/126)/(i+1)) ≤ 512^(J/126) := by
  let m := J/126
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos m)
  refine le_trans ?_ (power_majorant (J := J) (m := m) rfl)
  rw [Nat.factorial_eq_prod_range_add_one, ←prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ range m, (J+m) := prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => by
      rw [mul_comm]
      exact Nat.mul_div_le _ _
    _ = _ := by rw [prod_const,card_range]

end DirectOrder
end

/- ExcessSlots -/
section
namespace DirectOrder
open Finset

def slots (n j p : ℕ) : Finset ℕ := Ico (n/p^j/p) (n/p^j/(p-1))

theorem slots_order (n j : ℕ) {p q : ℕ} (pp : 0 < p) (h : p < q) :
    Disjoint (slots n j p) (slots n j q) := by
  apply disjoint_left.mpr
  intro i hi hj
  have a := (mem_Ico.mp hi).1
  have b := (mem_Ico.mp hj).2
  have e : n/q^j ≤ n/p^j := Nat.div_le_div_left (Nat.pow_le_pow_left h.le j) (by positivity)
  have d : n/q^j/(q-1) ≤ n/p^j/p :=
    (Nat.div_le_div_right e).trans (Nat.div_le_div_left (by omega) pp)
  omega

theorem slots_high (n j : ℕ) {p i : ℕ} (large : 126 < p) (hi : i ∈ slots n j p) :
    i < n/126^j/126 ∧ p ≤ (n/126^j+n/126^j/126)/(i+1) := by
  have t : n/p^j ≤ n/126^j := Nat.div_le_div_left
    (Nat.pow_le_pow_left large.le j) (by positivity)
  have r := (mem_Ico.mp hi).2
  have b : n/p^j/(p-1) ≤ n/126^j/126 :=
    (Nat.div_le_div_right t).trans (Nat.div_le_div_left (by omega) (by decide))
  refine ⟨lt_of_lt_of_le r b,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  have a := (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mp (Nat.succ_le_of_lt r)
  rw [Nat.mul_sub, mul_one, Nat.succ_eq_add_one] at a
  rw [mul_comm]
  omega

theorem level_bound (n j : ℕ) {A : Finset ℕ} (large : ∀ p ∈ A, 126 < p) :
    ∏ p ∈ A, p^(n/p^j/(p-1) - n/p^j/p) ≤ 512^(n/126^j/126) := by
  let J := n/126^j
  let f (i : ℕ) := (J+J/126)/(i+1)
  have dis : (A : Set ℕ).PairwiseDisjoint (slots n j) := by
    intro p hp q hq ne
    have u := large p hp
    have v := large q hq
    rcases ne.lt_or_gt with h|h
    · exact slots_order _ _ (by omega) h
    exact (slots_order _ _ (by omega) h).symm
  have sub : A.biUnion (slots n j) ⊆ range (J/126) := by
    intro i hi
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hi
    exact mem_range.mpr (slots_high n j (large p hp) h).1
  calc
    _ = ∏ p ∈ A, ∏ _i ∈ slots n j p, p := by simp only [prod_const,slots,Nat.card_Ico]
    _ ≤ ∏ p ∈ A, ∏ i ∈ slots n j p, f i := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => ?_)
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (slots_high n j (large p hp) hi).2)
    _ = ∏ i ∈ A.biUnion (slots n j), f i := (prod_biUnion dis).symm
    _ ≤ ∏ i ∈ range (J/126), f i := by
      apply prod_le_prod_of_subset_of_one_le' sub
      intro i hi _
      have h := mem_range.mp hi
      exact (Nat.le_div_iff_mul_le (by omega : 0 < i+1)).mpr (by omega)
    _ ≤ _ := price_bound J

end DirectOrder
end

/- ExcessBucket -/
section
namespace DirectOrder
open Finset

def bucket (A : Finset ℕ) (n j : ℕ) :=
  ∏ p ∈ A, p^(excess (n/p^j) p)

theorem bucket_step (n j : ℕ) {A : Finset ℕ} (prime : ∀ p ∈ A, p.Prime) :
    bucket A n j = (∏ p ∈ A, p^(n/p^j/(p-1)-n/p^j/p)) * bucket A n (j+1) := by
  rw [bucket,bucket,←prod_mul_distrib]
  refine prod_congr rfl (fun p hp => ?_)
  rw [excess_step _ (prime p hp),pow_add,pow_succ,Nat.div_div_eq_div_mul n (p^j) p]

theorem bucket_bound (n : ℕ) {A : Finset ℕ} (prime : ∀ p ∈ A, p.Prime)
    (large : ∀ p ∈ A, 126 < p) : bucket A n 0 ≤ 512^(n/125) := by
  suffices h : ∀ J j : ℕ, n/126^j = J → bucket A n j ≤ 512^(J/125) by
    exact h n 0 (by simp)
  intro J
  induction J using Nat.strong_induction_on with
  | h J ih =>
    intro j h
    by_cases z : J = 0
    · have e : bucket A n j = 1 := by
        refine prod_eq_one fun p hp => ?_
        have u := large p hp
        have b : n/p^j ≤ n/126^j := Nat.div_le_div_left
          (Nat.pow_le_pow_left u.le j) (by positivity)
        rw [excess_zero (prime p hp) (by omega),pow_zero]
      rw [e]
      exact Nat.one_le_pow _ _ (by decide)
    have l : J/126 < J := by omega
    have e : n/126^(j+1) = J/126 := by rw [pow_succ,←Nat.div_div_eq_div_mul,h]
    have a := level_bound n j large
    rw [h] at a
    rw [bucket_step n j prime]
    refine (Nat.mul_le_mul a (ih _ l _ e)).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end DirectOrder
end

/- ExcessPrimes -/
section
namespace DirectOrder

def lowPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
   103,107,109,113]

theorem distinct_low : lowPrimes.Nodup := by decide +kernel

theorem low_prime {p : ℕ} (hp : p ∈ lowPrimes.toFinset) : p.Prime := by
  have c : lowPrimes.all (fun q => decide q.Prime) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp c p (List.mem_toFinset.mp hp))

theorem low_mem {p : ℕ} (pr : p.Prime) (le : p ≤ 126) : p ∈ lowPrimes.toFinset := by
  have c : (List.range 127).all (fun q => decide (q.Prime → q ∈ lowPrimes)) = true := by
    decide +kernel
  exact List.mem_toFinset.mpr (of_decide_eq_true
    (List.all_eq_true.mp c p (List.mem_range.mpr (by omega))) pr)

def small (n : ℕ) := (lowPrimes.map (fun p => p^excess n p)).prod

theorem small_prod (n : ℕ) : small n = ∏ p ∈ lowPrimes.toFinset, p^excess n p :=
  (List.prod_toFinset _ distinct_low).symm

theorem small_pos (n : ℕ) : 0 < small n := by
  rw [small_prod]
  exact Finset.prod_pos fun _ hp => pow_pos (low_prime hp).pos _

end DirectOrder
end

/- ExcessBound -/
section
namespace DirectOrder
open FreeJordan Finset

theorem Fits.estimate {n x : ℕ} (h : Fits n x) (px : 0 < x) :
    x ≤ n.factorial * (small n * 512^(n/125)) := by
  let A := x.primeFactors.filter (fun p => 126 < p)
  have pr : ∀ p ∈ A, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have lg : ∀ p ∈ A, 126 < p := fun _ hp => (mem_filter.mp hp).2
  have pb : 0 < bucket A n 0 := prod_pos (fun p hp => pow_pos (pr p hp).pos _)
  have pc := Nat.mul_pos (small_pos n) pb
  have py := Nat.mul_pos (Nat.factorial_pos n) pc
  refine le_trans (Nat.le_of_dvd py ?_) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (bucket_bound n pr lg)))
  apply (Nat.factorization_le_iff_dvd px.ne' py.ne').mp
  intro p
  by_cases hp : p ∈ x.primeFactors
  · have pp := Nat.prime_of_mem_primeFactors hp
    have dv : p^excess n p ∣ small n * bucket A n 0 := by
      by_cases sm : p ≤ 126
      · apply dvd_mul_of_dvd_left
        rw [small_prod]
        exact dvd_prod_of_mem (fun q : ℕ => q^excess n q) (low_mem pp sm)
      apply dvd_mul_of_dvd_right
      have mem : p ∈ A := mem_filter.mpr ⟨hp,by omega⟩
      simp only [bucket,pow_zero,Nat.div_one]
      exact dvd_prod_of_mem (fun q : ℕ => q^excess n q) mem
    have a := (Nat.factorization_le_iff_dvd (pow_ne_zero _ pp.ne_zero) pc.ne').mpr dv p
    rw [Nat.factorization_pow_self pp,excess] at a
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) pc.ne',Finsupp.add_apply]
    have b := h p pp
    omega
  rw [show x.factorization p = 0 from Finsupp.notMem_support_iff.mp hp]
  exact Nat.zero_le _

theorem Fits.signed {n x : ℕ} (h : Fits n (gain n*x)) (px : 0 < x)
    (b : 2 * (small n * 512^(n/125)) ≤ gain n * 2^n) :
    2*x ≤ 2^n * n.factorial := by
  apply Nat.le_of_mul_le_mul_left _ (gain_pos n)
  calc
    _ = 2 * (gain n * x) := mul_left_comm _ _ _
    _ ≤ 2 * (n.factorial * (small n * 512^(n/125))) :=
      Nat.mul_le_mul_left _ (h.estimate (Nat.mul_pos (gain_pos _) px))
    _ = 2 * (small n * 512^(n/125)) * n.factorial := by rw [mul_comm n.factorial, ←mul_assoc]
    _ ≤ (gain n * 2^n) * n.factorial := Nat.mul_le_mul_right _ b
    _ = _ := mul_assoc _ _ _

end DirectOrder
end

/- LinearExcess -/
section
namespace DirectOrder

theorem ex_layer (n : ℕ) {p : ℕ} (pr : p.Prime) :
    (n/(p-1)-n/p) * (p-1)^2 + n/p ≤ n + (p-1)^2 := by
  have two := pr.two_le
  have le : n/p ≤ n/(p-1) := Nat.div_le_div_left (by omega) (by omega)
  have e : n/p*(p-1) + n/p = p*(n/p) := by
    rw [mul_comm (n/p),←Nat.succ_mul,show (p-1).succ = p by omega]
  have a : (n/(p-1)-n/p)*(p-1) + n/p*(p-1) ≤ n := by
    rw [←add_mul,Nat.sub_add_cancel le, mul_comm]
    exact Nat.mul_div_le _ _
  have step : (n/(p-1)-n/p)*(p-1) ≤ n/p+(p-1) := by
    have u := Nat.div_add_mod n p
    have v := Nat.mod_lt n pr.pos
    omega
  have b := Nat.mul_le_mul_right (p-1) step
  rw [mul_assoc,add_mul,←pow_two] at b
  have := Nat.mul_div_le n p
  omega

theorem excess_linear (n : ℕ) {p : ℕ} (pr : p.Prime) :
    ∃ t : ℕ, excess n p * (p-1)^2 ≤ n + t * (p-1)^2 ∧ p^t ≤ max (2*n) 1 := by
  have two := pr.two_le
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n < p-1
    · exact ⟨0,by rw [excess_zero pr sm,zero_mul];omega, by rw [pow_zero];omega⟩
    obtain ⟨t,h,b⟩ := ih (n/p) (Nat.div_lt_self (by omega) pr.one_lt)
    refine ⟨t+1,?_,?_⟩
    · rw [excess_step n pr,add_mul,Nat.succ_mul]
      have := ex_layer n pr
      omega
    rw [pow_succ]
    have le := Nat.mul_div_le n p
    rcases le_total 1 (2*(n/p)) with u|u
    · rw [max_eq_left u] at b
      exact (Nat.mul_le_mul_right p b).trans (by rw [mul_assoc,mul_comm (n/p)];omega)
    rw [max_eq_right u] at b
    exact (Nat.mul_le_mul_right p b).trans (by omega)

end DirectOrder
end

/- ScaledSmall — A uniform estimate beyond the finite tables. -/
section
namespace DirectOrder
open Finset

def slope (p : ℕ) : ℕ := 36000/(p-1)^2 + 1

theorem slope_bound {p : ℕ} (pr : p.Prime) : 36000 ≤ slope p * (p-1)^2 := by
  exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos (Nat.sub_pos_of_lt pr.one_lt) 2)).mp
    (Nat.lt_succ_self _))

theorem powers_control {n : ℕ} (large : 8192 ≤ n) : max (2*n) 1 ≤ 2^(n/512) := by
  have aux : ∀ k : ℕ, 16 ≤ k → 1024*(k+1) ≤ 2^k := by
    intro k h
    induction k, h using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ];omega
  have := aux (n/512) (by omega)
  omega

theorem power_mono {a b : ℕ} (h : a ≤ b) (d : ℕ) : a^d ≤ b^d :=
  Nat.pow_le_pow_left h d

theorem power_reflect {a b d : ℕ} (nd : d ≠ 0) (h : a^d ≤ b^d) : a ≤ b :=
  (Nat.pow_le_pow_iff_left nd).mp h

theorem scaled_power {n p : ℕ} (large : 8192 ≤ n) (pr : p.Prime) :
    (p^excess n p)^36000 ≤ (p^slope p)^n * (2^(n/512))^36000 := by
  obtain ⟨t,ht,hb⟩ := excess_linear n pr
  have u := slope_bound pr
  have pos : 0 < (p-1)^2 := pow_pos (Nat.sub_pos_of_lt pr.one_lt) _
  have b : excess n p * 36000 ≤ slope p * n + t * 36000 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = (excess n p * (p-1)^2) * 36000 := by rw [mul_right_comm]
      _ ≤ (n + t*(p-1)^2) * 36000 := Nat.mul_le_mul_right _ ht
      _ = n*36000 + t*(p-1)^2*36000 := add_mul _ _ _
      _ ≤ n*(slope p*(p-1)^2) + t*(p-1)^2*36000 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ u) _
      _ = _ := by ring
  calc
    _ = p^(excess n p * 36000) := (pow_mul _ _ _).symm
    _ ≤ p^(slope p * n + t * 36000) := Nat.pow_le_pow_right pr.pos b
    _ = (p^slope p)^n * (p^t)^36000 := by rw [pow_add,pow_mul,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (power_mono (hb.trans (powers_control large)) 36000)

theorem slopes_product :
    ∏ p ∈ lowPrimes.toFinset, p^slope p ≤ 2^63410 := by
  rw [List.prod_toFinset _ distinct_low]
  decide +kernel

theorem small_scale {n : ℕ} (large : 8192 ≤ n) :
    (small n)^36000 ≤ 2^(63410*n + (n/512)*36000*30) := by
  rw [small_prod,←prod_pow]
  calc
    _ ≤ ∏ p ∈ lowPrimes.toFinset, ((p^slope p)^n * (2^(n/512))^36000) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => scaled_power large (low_prime hp)
    _ = (∏ p ∈ lowPrimes.toFinset, p^slope p)^n * ((2^(n/512))^36000)^30 := by
      rw [prod_mul_distrib,prod_pow,prod_const,List.toFinset_card_of_nodup distinct_low]
      rfl
    _ ≤ (2^63410)^n * ((2^(n/512))^36000)^30 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left slopes_product _)
    _ = _ := by rw [pow_add,pow_mul,pow_mul,pow_mul]

end DirectOrder
end

/- ScaledGain -/
section
namespace DirectOrder

def baseGain : ℕ := 2^54000 * 3^3000 * 7^1500 * 11^900 * 19^500

theorem baseGain_le : 2^68203 ≤ baseGain := by decide +kernel

theorem rounded_gain (n : ℕ) :
    2^(n/2+n) * 3^((n/2+5)/6) * 7^((n/6+3)/4+1) *
        11^((n/10+3)/4+1) * 19^((n/18+3)/4+1) ≤ 2^11 * (gain n * 2^n) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (by decide : 7*11*19 ≤ 2^11))
  rw [pow_add,pow_succ,pow_succ,pow_succ,gain]
  exact le_of_eq (by ac_rfl)

theorem lower_gain {n : ℕ} (ev : Even n) :
    2^(68203*n) ≤ (2^11 * (gain n * 2^n))^36000 := by
  obtain ⟨m,hm⟩ := ev
  rw [pow_mul]
  refine (Nat.pow_le_pow_left baseGain_le _).trans (le_trans ?_
    (power_mono (rounded_gain n) 36000))
  unfold baseGain
  simp only [mul_pow,←pow_mul]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_) ?_
  all_goals exact Nat.pow_le_pow_right (by decide) (by omega)

end DirectOrder
end

/- ScaledBounds -/
section
namespace DirectOrder

theorem large_scale {n : ℕ} (large : 8192 ≤ n) :
    (2^12 * (small n * 512^(n/125)))^36000 ≤ 2^(68203*n) := by
  rw [mul_pow,mul_pow]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (small_scale large))).trans ?_
  rw [show (512:ℕ) = 2^9 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem large_range {n : ℕ} (ev : Even n) (large : 8192 ≤ n) :
    2 * (small n * 512^(n/125)) ≤ gain n * 2^n := by
  have h := power_reflect (by decide : (36000:ℕ) ≠ 0)
    ((large_scale large).trans (lower_gain ev))
  rw [show (2:ℕ)^12 = 2^11*2 by decide,mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

end DirectOrder
end

/- ExcessIntervals — Short intervals allow one calculation to cover several ranks. -/
section
namespace DirectOrder

def spread : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k+1, a, b, p =>
    if b < p-1 then 0 else b/(p-1) - a/p + spread k (a/p) (b/p) p

theorem spread_le (k : ℕ) {p a b n : ℕ} (pr : p.Prime)
    (l : a ≤ n) (u : n ≤ b) (lt : b < p^k) : excess n p ≤ spread k a b p := by
  have two := pr.two_le
  induction k generalizing a b n with
  | zero =>
    rw [pow_zero] at lt
    rw [excess_zero pr (by omega)]
    exact Nat.zero_le _
  | succ k ih =>
    rw [spread]
    split
    · rw [excess_zero pr (by omega)]
    rw [excess_step n pr]
    refine Nat.add_le_add
      (tsub_le_tsub (Nat.div_le_div_right u) (Nat.div_le_div_right l)) ?_
    exact ih (Nat.div_le_div_right l) (Nat.div_le_div_right u)
      ((Nat.div_lt_iff_lt_mul pr.pos).mpr (by rwa [pow_succ] at lt))

def envelope (a b : ℕ) := (lowPrimes.map fun p => p^spread 13 a b p).prod

theorem small_envelope {n a b : ℕ} (l : a ≤ n) (u : n ≤ b) (lt : b < 8192) :
    small n ≤ envelope a b := by
  rw [small_prod,envelope,←List.prod_toFinset _ distinct_low]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => ?_)
  have pr := low_prime hp
  have hi : 8192 ≤ p^13 := Nat.pow_le_pow_left pr.two_le 13
  exact Nat.pow_le_pow_right pr.pos (spread_le _ pr l u (lt_of_lt_of_le lt hi))

theorem gain_mono {a n : ℕ} (h : a ≤ n) : gain a ≤ gain n := by
  unfold gain
  repeat' first | apply Nat.mul_le_mul | apply Nat.pow_le_pow_right (by decide)
  all_goals omega

def intervalTest (a b : ℕ) : Bool :=
  decide (2 * (envelope a b * 512^(b/125)) ≤ gain a * 2^a)

theorem test_sound {n a b : ℕ} (l : a ≤ n) (u : n ≤ b) (lt : b < 8192)
    (ok : intervalTest a b = true) : 2 * (small n * 512^(n/125)) ≤ gain n * 2^n := by
  unfold intervalTest at ok
  refine le_trans ?_ ((of_decide_eq_true ok).trans
    (Nat.mul_le_mul (gain_mono l) (Nat.pow_le_pow_right (by decide) l)))
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (small_envelope l u lt)
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right u)))

end DirectOrder
end

/- IntervalTable -/
section
namespace DirectOrder

def row (a w i : ℕ) : Bool := intervalTest (a + w*i) (a + w*i + (w-2))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem band288 : (List.range 112).all (row 288 2) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem band512 : (List.range 98).all (row 512 4) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem band904 : (List.range 143).all (row 904 8) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem band2048 : (List.range 128).all (row 2048 16) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem band4096 : (List.range 128).all (row 4096 32) = true := by decide +kernel

theorem middle_range {n : ℕ} (even : Even n) (lo : 286 < n) (hi : n < 8192) :
    2 * (small n * 512^(n/125)) ≤ gain n * 2^n := by
  obtain ⟨m,hm⟩ := even
  by_cases h288 : n < 512
  · have b := List.all_eq_true.mp band288 ((n-288)/2) (List.mem_range.mpr (by omega))
    unfold row at b
    exact test_sound (by omega) (by omega) (by omega) b
  by_cases h512 : n < 904
  · have b := List.all_eq_true.mp band512 ((n-512)/4) (List.mem_range.mpr (by omega))
    unfold row at b
    exact test_sound (by omega) (by omega) (by omega) b
  by_cases h904 : n < 2048
  · have b := List.all_eq_true.mp band904 ((n-904)/8) (List.mem_range.mpr (by omega))
    unfold row at b
    exact test_sound (by omega) (by omega) (by omega) b
  by_cases h2048 : n < 4096
  · have b := List.all_eq_true.mp band2048 ((n-2048)/16) (List.mem_range.mpr (by omega))
    unfold row at b
    exact test_sound (by omega) (by omega) (by omega) b
  have b := List.all_eq_true.mp band4096 ((n-4096)/32) (List.mem_range.mpr (by omega))
  unfold row at b
  exact test_sound (by omega) (by omega) (by omega) b

end DirectOrder
end

/- UniformAll -/
section
namespace DirectOrder
open Module Shortest
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

theorem signed_bound (dim : finrank ℚ V = n) (ev : Even n) (lo : 0 < n)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) (ir : RootGeometry.Irred G) :
    2 * Nat.card G ≤ 2^n * n.factorial := by
  have h : Fits n (gain n * Nat.card G) := prime_bounds dim (by omega) det mx ir
  by_cases small : n ≤ 286
  · exact short_range dim ev lo small h det mx ir
  apply h.signed Nat.card_pos
  by_cases middle : n < 8192
  · exact middle_range ev (by omega) middle
  exact large_range ev (by omega)

end DirectOrder
end

/- UniformSong — Induction on the full dimension and the final equality. -/
section
namespace DirectOrder
open Matrix OMA.S_oeis_a085495_c2 SongBlocks

theorem doubling (d : ℕ) : LowRank.Doubles d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ hd lo G fG det
    rcases Nat.even_or_odd d with ev|od
    · by_cases mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K
      · by_cases ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤
        · have bound := signed_bound hd ev lo det mx ir
          obtain ⟨K,hK,sz⟩ := signed d
          obtain ⟨E,_⟩ := coordinates hd
          let iso := K.equivMapOfInjective E.toMonoidHom E.injective
          refine ⟨_,Finite.of_equiv _ iso.toEquiv,?_⟩
          rw [← Nat.card_congr iso.toEquiv,sz]
          exact bound
        push Not at ir
        obtain ⟨P,hP,ne,nt⟩ := ir
        have hp := Submodule.finrank_lt nt
        have w : ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4 * Nat.card G ≤ Nat.card K := by
          refine split_case G det mx P hP
            (ih (Module.finrank ℚ P) (by omega) P rfl (Submodule.one_le_finrank_iff.mpr ne)) ?_
          intro Q hQ
          have hdim := Submodule.finrank_add_eq_of_isCompl hQ
          have hne := Submodule.one_le_finrank_iff.mpr ne
          exact ih (Module.finrank ℚ Q) (by omega) Q rfl (by omega)
        obtain ⟨K,hK,hc⟩ := w
        exact ⟨K,hK,by omega⟩
      push Not at mx
      obtain ⟨K,hK,hsub,hne⟩ := mx
      exact ⟨K,hK,LowRank.proper_double (lt_of_le_of_ne hsub hne)⟩
    apply from_matrix hd _ G det
    intro A hA
    obtain ⟨K,hK,e⟩ := SongDeterminant.double od A
    exact ⟨K,hK,e.ge⟩

theorem compare_orders {n : ℕ} (lo : 1 ≤ n)
    (cover : ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K) :
    2 * maxSL n = maxGL n := by
  set A := {k | ∃ H : Subgroup (GL (Fin n) ℚ), Finite H ∧ Nat.card H = k} with hAdef
  set B := {k | ∃ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}
    with hBdef
  have hBA : ∀ k ∈ B, ∃ a ∈ A, 2*k ≤ a := by
    rintro _ ⟨H,hH,rfl⟩
    obtain ⟨K,hK,le⟩ := cover H hH
    exact ⟨_,⟨K,hK,rfl⟩,le⟩
  have hAB : ∀ k ∈ A, ∃ j ∈ B, k ≤ 2 * j := by
    rintro _ ⟨H, hH, rfl⟩
    obtain ⟨K, hK, hle⟩ := SongDeterminant.halve H
    exact ⟨_, ⟨K, hK, rfl⟩, hle⟩
  have hA1 : A.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  have hB1 : B.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  show 2 * sSup B = sSup A
  have hAb : BddAbove A := by
    let V := Fin n → ℚ
    have hd : Module.finrank ℚ V = n := by simp [V]
    obtain ⟨E,_⟩ := coordinates hd
    refine ⟨FreeJordan.minkowskiNumber n,?_⟩
    rintro k ⟨H,hH,rfl⟩
    let iso := H.equivMapOfInjective E.toMonoidHom E.injective
    have f : Finite (H.map E.toMonoidHom) := Finite.of_equiv _ iso.toEquiv
    rw [Nat.card_congr iso.toEquiv]
    exact Nat.le_of_dvd (TraceGap.positive _) (FreeJordan.order_dvd hd lo _)
  have hBb : BddAbove B := by
    obtain ⟨b,hb⟩ := hAb
    refine ⟨b,fun k hk => ?_⟩
    obtain ⟨j,hj,hkj⟩ := hBA k hk
    exact (show k ≤ 2*k by omega).trans (hkj.trans (hb hj))
  have largestGL := Nat.sSup_mem hA1 hAb
  have largestSL := Nat.sSup_mem hB1 hBb
  apply le_antisymm
  · obtain ⟨a,ha,le⟩ := hBA _ largestSL
    exact le.trans (le_csSup hAb ha)
  · obtain ⟨j,hj,hkj⟩ := hAB _ largestGL
    exact hkj.trans (Nat.mul_le_mul_left 2 (le_csSup hBb hj))

theorem song : ∀ d : ℕ, 1 ≤ d → 2 * maxSL d = maxGL d := by
  intro d lo
  apply compare_orders lo
  intro H hH
  let V := Fin d → ℚ
  have hd : Module.finrank ℚ V = d := by simp [V]
  obtain ⟨E,hE⟩ := coordinates hd
  let F := E.toMonoidHom.comp SpecialLinearGroup.toGL
  have inj : Function.Injective F := E.injective.comp SpecialLinearGroup.toGL_injective
  let iso := H.equivMapOfInjective F inj
  have det (x) (hx : x ∈ H.map F) : LinearEquiv.det x = 1 := by
    obtain ⟨a,_,rfl⟩ := hx
    change LinearEquiv.det (E (SpecialLinearGroup.toGL a)) = _
    rw [hE];ext;simp
  obtain ⟨K,hK,hle⟩ := doubling d V hd lo (H.map F)
    (Finite.of_equiv _ iso.toEquiv) det
  let iso' := K.equivMapOfInjective E.symm.toMonoidHom E.symm.injective
  refine ⟨_,Finite.of_equiv _ iso'.toEquiv,?_⟩
  rw [← Nat.card_congr iso'.toEquiv,Nat.card_congr iso.toEquiv]
  exact hle

end DirectOrder
end


namespace A085495Int
open Matrix OMA.S_oeis_a085495_c2

theorem gl_sets (n : ℕ) :
    {k | ∃ H : Subgroup (GL (Fin n) ℚ), Finite H ∧ Nat.card H = k} =
      {k | ∃ H : Subgroup (GL (Fin n) ℤ), Finite H ∧ Nat.card H = k} := by
  ext k
  constructor
  · rintro ⟨H, hH, rfl⟩
    let V := Fin n → ℚ
    have hd : Module.finrank ℚ V = n := by simp [V]
    obtain ⟨E, -⟩ := SongBlocks.coordinates (V := V) hd
    let iso := H.equivMapOfInjective E.toMonoidHom E.injective
    let G := H.map E.toMonoidHom
    have : Finite G := Finite.of_equiv _ iso.toEquiv
    obtain ⟨f, hf, -⟩ := FreeJordan.integral_action hd G
    let iso2 := MonoidHom.ofInjective hf
    refine ⟨f.range, Finite.of_equiv _ iso2.toEquiv, ?_⟩
    rw [← Nat.card_congr iso2.toEquiv, ← Nat.card_congr iso.toEquiv]
  · rintro ⟨H, hH, rfl⟩
    let ι : GL (Fin n) ℤ →* GL (Fin n) ℚ := GeneralLinearGroup.map (Int.castRingHom ℚ)
    have inj : Function.Injective ι := by
      intro a b h
      apply Units.ext
      ext i j
      have := congrArg (fun x : GL (Fin n) ℚ => (x : Matrix (Fin n) (Fin n) ℚ) i j) h
      simpa [ι] using this
    let iso := H.equivMapOfInjective ι inj
    exact ⟨H.map ι, Finite.of_equiv _ iso.toEquiv, (Nat.card_congr iso.toEquiv).symm⟩

theorem sl_sets (n : ℕ) :
    {k | ∃ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k} =
      {k | ∃ H : Subgroup (SpecialLinearGroup (Fin n) ℤ), Finite H ∧ Nat.card H = k} := by
  ext k
  constructor
  · rintro ⟨H, hH, rfl⟩
    let V := Fin n → ℚ
    have hd : Module.finrank ℚ V = n := by simp [V]
    obtain ⟨E, hE⟩ := SongBlocks.coordinates (V := V) hd
    let F := E.toMonoidHom.comp SpecialLinearGroup.toGL
    have inj : Function.Injective F := E.injective.comp SpecialLinearGroup.toGL_injective
    let iso := H.equivMapOfInjective F inj
    let G := H.map F
    have : Finite G := Finite.of_equiv _ iso.toEquiv
    have det (x) (hx : x ∈ G) : LinearEquiv.det x = 1 := by
      obtain ⟨a, _, rfl⟩ := hx
      change LinearEquiv.det (E (SpecialLinearGroup.toGL a)) = _
      rw [hE]; ext; simp
    obtain ⟨f, hf, hdet⟩ := FreeJordan.integral_action hd G
    have hdet' := hdet det
    have hval (x : G) : (f x : Matrix (Fin n) (Fin n) ℤ).det = 1 := by
      have := congrArg Units.val (hdet' x)
      simpa using this
    let g : G →* SpecialLinearGroup (Fin n) ℤ :=
      { toFun := fun x => ⟨(f x : Matrix (Fin n) (Fin n) ℤ), hval x⟩
        map_one' := by
          apply Subtype.ext
          simp
        map_mul' := by
          intro x y
          apply Subtype.ext
          show ((f (x * y) : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
            (f x : Matrix (Fin n) (Fin n) ℤ) * (f y : Matrix (Fin n) (Fin n) ℤ)
          rw [map_mul, Units.val_mul] }
    have ginj : Function.Injective g := by
      intro x y h
      apply hf
      apply Units.ext
      exact congrArg Subtype.val h
    let iso2 := MonoidHom.ofInjective ginj
    refine ⟨g.range, Finite.of_equiv _ iso2.toEquiv, ?_⟩
    rw [← Nat.card_congr iso2.toEquiv, ← Nat.card_congr iso.toEquiv]
  · rintro ⟨H, hH, rfl⟩
    let ι : SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℚ :=
      SpecialLinearGroup.map (Int.castRingHom ℚ)
    have inj : Function.Injective ι := by
      intro a b h
      apply Subtype.ext
      ext i j
      have := congrArg (fun x : SpecialLinearGroup (Fin n) ℚ => (x : Matrix (Fin n) (Fin n) ℚ) i j) h
      simpa [ι] using this
    let iso := H.equivMapOfInjective ι inj
    exact ⟨H.map ι, Finite.of_equiv _ iso.toEquiv, (Nat.card_congr iso.toEquiv).symm⟩

theorem integral (n : ℕ) : maxGL n = maxGLZ n ∧ maxSL n = maxSLZ n := by
  refine ⟨?_, ?_⟩
  · unfold maxGL maxGLZ
    rw [gl_sets]
  · unfold maxSL maxSLZ
    rw [sl_sets]

end A085495Int

theorem OMA.solution : type_of% @OMA.S_oeis_a085495_c2.main := ⟨DirectOrder.song, A085495Int.integral⟩
