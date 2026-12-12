import OMAStatements.S_mo_316116
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_316116
open scoped TensorProduct

namespace X176w1C

theorem cell_part :
    (Function.Surjective aug ∧
      (∀ r : Cell, r = r.1 • gen + r.2 • act gen) ∧
      (∀ r, act (act r) = r ∧ boundary (act r) = act (boundary r) ∧ aug (act r) = aug r) ∧
      LinearMap.range boundary = LinearMap.ker aug ∧
      LinearMap.range boundary = LinearMap.ker boundary) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a; exact ⟨(a, 0), by simp [aug]⟩
  · intro r; ext <;> simp [gen, act]
  · intro r
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp [act]
    · ext <;> simp [act, boundary, add_comm]
    · simp [act, aug, add_comm]
  · ext ⟨a, b⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, boundary, act, aug, LinearMap.add_apply,
      LinearMap.id_apply, LinearEquiv.coe_coe, LinearEquiv.prodComm_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.exists, Prod.swap_prod_mk, Prod.mk_add_mk, Prod.mk.injEq]
    revert a b; decide
  · ext ⟨a, b⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, boundary, act, LinearMap.add_apply,
      LinearMap.id_apply, LinearEquiv.coe_coe, LinearEquiv.prodComm_apply,
      Prod.exists, Prod.swap_prod_mk, Prod.mk_add_mk, Prod.mk.injEq, Prod.mk_eq_zero]
    revert a b; decide

theorem two_zero {B : Type} [CommRing B] [Algebra K B] (x : B) : x + x = 0 := by
  have : x + x = ((1 : K) + 1) • x := by rw [add_smul, one_smul]
  rw [this, show ((1 : K) + 1) = 0 by decide, zero_smul]

theorem aug_act (r : Cell) : aug (act r) = aug r := by simp [act, aug, add_comm]

theorem decomp {B : Type} [CommRing B] [Algebra K B] (f : Cell →ₗ[K] B) (r : Cell) :
    f r = r.1 • f gen + r.2 • f (act gen) := by
  conv_lhs => rw [show r = r.1 • gen + r.2 • act gen by ext <;> simp [gen, act]]
  rw [map_add, map_smul, map_smul]

theorem inv_iff (B : Type) [CommRing B] [Algebra K B] (f : Cell →ₗ[K] B) :
      (∀ r, f (act r) = f r) ↔
        (∀ r, f r = aug r • f gen) ∧ (∀ r, f (boundary r) = 0) := by
  constructor
  · intro h
    refine ⟨fun r => ?_, fun r => ?_⟩
    · rw [decomp f r, h gen, ← add_smul]; simp [aug]
    · simp only [boundary, LinearMap.add_apply, LinearMap.id_apply, map_add, h]
      exact two_zero _
  · intro h r
    rw [h.1, h.1 r, aug_act]

theorem poly_part (B : Type) [CommRing B] (p : Polynomial B) (q k : ℕ) :
      (∀ ρ : Polynomial B →+* B, (∀ a, ρ (Polynomial.C a) = a) → ρ Polynomial.X = 0 →
        ρ p = restrictPoint p) ∧
      restrictPoint p = p.coeff 0 ∧
      (0 < q → ∀ x : B, x ≠ 0 → proposedSq p q 0 ≠ x) ∧
      proposedSq p q k = (if k = q then coefficientSq p q k else 0) ∧
      (proposedSq p q k = coefficientSq p q k ↔ k = q ∨ coefficientSq p q k = 0) := by
  have key : proposedSq p q k = (if k = q then coefficientSq p q k else 0) := by
    unfold proposedSq coefficientSq restrictPoint
    by_cases hk : k = q
    · subst hk; simp
    · by_cases hk' : k ≤ q
      · simp [hk, hk', Polynomial.eval_monomial, show q - k ≠ 0 by omega]
      · simp [hk, hk']
  refine ⟨?_, ?_, ?_, key, ?_⟩
  · intro ρ h1 h2
    have : ρ = Polynomial.evalRingHom 0 := by
      apply Polynomial.ringHom_ext
      · intro a; simp [h1]
      · simp [h2]
    rw [this]; rfl
  · exact (Polynomial.coeff_zero_eq_eval_zero p).symm
  · intro hq x hx
    unfold proposedSq restrictPoint
    simp only [zero_le, if_true, Nat.sub_zero, Polynomial.eval_monomial]
    rw [zero_pow (by omega), mul_zero]
    exact fun h => hx h.symm
  · rw [key]
    by_cases hk : k = q
    · simp [hk]
    · simp only [hk, if_false, false_or]
      exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem mayD_nat {A B : Type} [AddCommGroup A] [Module K A] [CommRing B] [Algebra K B]
    (F : Family A B) (x : A) (i : ℕ) : mayD F x (i : ℤ) = F i gen (x ⊗ₜ[K] x) := by
  unfold mayD; simp

theorem family_part (A B : Type) [AddCommGroup A] [Module K A] [CommRing B] [Algebra K B]
    (F : Family A B) (hF : Equivariant F) (x : A) (q k : ℕ) :
      (∀ i r, contract F x i r = aug r • mayD F x i ∧ contract F x i (boundary r) = 0) ∧
      coefficientSq (expansion F x q) q k = maySq F x q k ∧
      restrictPoint (expansion F x q) = maySq F x q q ∧
      (k < q → maySq F x q k ≠ 0 → proposedSq (expansion F x q) q k ≠ maySq F x q k) := by
  have hinv : ∀ i r, contract F x i (act r) = contract F x i r := by
    intro i r
    simp only [contract, LinearMap.flip_apply]
    exact hF i r x x
  have hc : ∀ i, contract F x i (act gen) = mayD F x i := by
    intro i
    rw [hinv, mayD_nat]; rfl
  have hcoef : ∀ k, coefficientSq (expansion F x q) q k = maySq F x q k := by
    intro k
    unfold coefficientSq maySq expansion
    by_cases hk : k ≤ q
    · simp only [hk, if_true, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.mpr (by omega)), hc]
      congr 1
      omega
    · simp only [hk, if_false]
      unfold mayD
      rw [if_pos (by omega)]
  refine ⟨fun i r => ?_, hcoef k, ?_, ?_⟩
  · have := (inv_iff B (contract F x i)).mp (hinv i)
    refine ⟨?_, this.2 r⟩
    rw [this.1 r, ← hc, hinv]
  · rw [← hcoef q, (poly_part B (expansion F x q) q q).2.1]
    simp [coefficientSq]
  · intro hk hne
    rw [(poly_part B (expansion F x q) q k).2.2.2.1, if_neg (by omega)]
    exact fun h => hne h.symm

theorem sphere_ne : Nonempty SphereInf := by
  refine ⟨⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · apply Set.Finite.subset (Set.finite_singleton 0)
    intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      Decidable.not_not] at hi
    simp [hi]
  · simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact tsum_ite_eq 0 1

theorem anti_inv : Function.Involutive antipode := by
  intro x
  apply Subtype.ext
  funext i
  simp [antipode]

theorem anti_ne (b : SphereInf) : antipode b ≠ b := by
  intro h
  have h0 : ∀ i, b.val i = 0 := by
    intro i
    have := congrArg (fun y : SphereInf => y.val i) h
    simp only [antipode] at this
    linarith
  have := b.property.2
  simp [h0] at this

variable {X : Type} [TopologicalSpace X] {q : ℕ}

theorem theta_eq (b : SphereInf) (w : W) (a c : Co X q) (s : C(Δ (q+q), X)) :
    theta b w a c s = w b * a (s.comp (face (fun i => ⟨i.val, by omega⟩))) *
      c (s.comp (face (fun i => ⟨q+i.val, by omega⟩))) := rfl

theorem rel_mem (w : W) (a c : Co X q) :
    pureInput (w ∘ antipode) a c - pureInput w c a ∈ relations X q :=
  Submodule.subset_span ⟨w, a, c, rfl⟩

theorem lift_iff (F : Triple X q →ₗ[K] Co X (q+q)) :
        (∀ (w : W) (a c : Co X q),
          F (pureInput (w ∘ antipode) c a) = F (pureInput w a c)) ↔
        ∃ T : (Triple X q ⧸ relations X q) →ₗ[K] Co X (q+q),
          ∀ z, T ((relations X q).mkQ z) = F z := by
  constructor
  · intro h
    have hle : relations X q ≤ LinearMap.ker F := by
      unfold relations
      rw [Submodule.span_le]
      rintro z ⟨w, a, c, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      rw [h w c a, sub_self]
    exact ⟨(relations X q).liftQ F hle, fun z => rfl⟩
  · rintro ⟨T, hT⟩ w a c
    have h0 : (relations X q).mkQ (pureInput (w ∘ antipode) c a - pureInput w a c) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact rel_mem w c a
    have := hT (pureInput (w ∘ antipode) c a - pureInput w a c)
    rw [h0, map_zero, map_sub] at this
    exact (sub_eq_zero.mp this.symm)

theorem not_bal [Nonempty X] (b : SphereInf) :
    ¬ ∀ (w : W) (a c : Co X q), theta b (w ∘ antipode) c a = theta b w a c := by
  classical
  intro h
  obtain ⟨x0⟩ := ‹Nonempty X›
  have := congrFun (h (fun y => if y = b then 1 else 0) (fun _ => 1) (fun _ => 1))
    (ContinuousMap.const _ x0)
  rw [theta_eq, theta_eq] at this
  simp [anti_ne b] at this

theorem not_desc [Nonempty X] (b : SphereInf) :
    ¬ ∃ T : (Triple X q ⧸ relations X q) → Co X (q+q),
        ∀ (w : W) (a c : Co X q), T (balancedInput w a c) = theta b w a c := by
  rintro ⟨T, hT⟩
  apply not_bal (X := X) (q := q) b
  intro w a c
  rw [← hT, ← hT]
  congr 1
  unfold balancedInput
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact rel_mem w c a

end X176w1C

open X176w1C in
theorem OMA.solution : type_of% @OMA.S_mo_316116.main := by
  refine ⟨cell_part, fun B _ _ f => inv_iff B f, fun B _ p q k => poly_part B p q k,
    fun A B _ _ _ _ F hF x q k => family_part A B F hF x q k, sphere_ne, anti_inv, ?_⟩
  intro X _ _ q b
  exact ⟨theta_eq b, lift_iff, not_bal b, not_desc b⟩
