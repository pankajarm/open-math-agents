import OMAStatements.S_mo_202788_c2
import Mathlib

namespace K3202788
open OMA.S_mo_202788_c2
open scoped LinearAlgebra.Projectivization

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

/-- the equation on vectors -/
def eqn (a : ZMod 2) (f : MvPolynomial (Fin 3) (ZMod 2)) (v : Fin 4 → F) : Prop :=
  v 0 ^ 4 + algebraMap (ZMod 2) F a * v 3 ^ 2 * v 0 ^ 2 + v 0 * v 3 ^ 3 =
    MvPolynomial.aeval ![v 1, v 2, v 3] f

lemma hom {f : MvPolynomial (Fin 3) (ZMod 2)} (hf : f.IsHomogeneous 4) (c : F) (u : Fin 3 → F) :
    MvPolynomial.aeval (fun i => c * u i) f = c ^ 4 * MvPolynomial.aeval u f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h4 : ∑ i, d i = 4 := by
    have := hf (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h4]
  ring

lemma eqn_smul {f : MvPolynomial (Fin 3) (ZMod 2)} (hf : f.IsHomogeneous 4) (a : ZMod 2)
    {c : F} (hc : c ≠ 0) (v : Fin 4 → F) : eqn a f (c • v) ↔ eqn a f v := by
  unfold eqn
  have e : (![(c • v) 1, (c • v) 2, (c • v) 3] : Fin 3 → F) = fun i => c * ![v 1, v 2, v 3] i := by
    funext i; fin_cases i <;> rfl
  rw [e, hom hf]
  simp only [Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 4 hc)
    rw [← h]; ring
  · intro h
    rw [← h]; ring

lemma aeval_zero' {f : MvPolynomial (Fin 3) (ZMod 2)} (hf : f.IsHomogeneous 4) :
    MvPolynomial.aeval (fun _ => (0 : F)) f = 0 := by
  have := hom hf (0 : F) (fun _ => 0)
  simpa using this

lemma two0 : (2 : F) = 0 := by
  have h := congrArg (algebraMap (ZMod 2) F) (show (2 : ZMod 2) = 0 by decide)
  rwa [map_ofNat, map_zero] at h

/-- the additive polynomial on the chart `W = 1` -/
def L (a : ZMod 2) (x : F) : F := x ^ 4 + algebraMap (ZMod 2) F a * x ^ 2 + x

lemma L_add (a : ZMod 2) (x y : F) : L a (x + y) = L a x + L a y := by
  unfold L
  linear_combination (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 +
    algebraMap (ZMod 2) F a * x * y) * (two0 : (2 : F) = 0)

lemma pow4_inj : Function.Injective (fun x : F => x ^ 4) := by
  intro x y h
  have h1 : (x - y) ^ 4 = 0 := by
    have h' : x ^ 4 = y ^ 4 := h
    linear_combination h' + (-2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 - 2 * x * y ^ 3 + y ^ 4) *
      (two0 : (2 : F) = 0)
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h1)

/-- the affine points with `W = 1` -/
def S (a : ZMod 2) (f : MvPolynomial (Fin 3) (ZMod 2)) (F : Type) [Field F] [Algebra (ZMod 2) F] : Type :=
  {u : F × F × F // L a u.1 = MvPolynomial.aeval ![u.2.1, u.2.2, 1] f}

variable [Fintype F]

instance (a : ZMod 2) (f : MvPolynomial (Fin 3) (ZMod 2)) : Finite (S a f F) := by
  unfold S; infer_instance

lemma cone_proj {f : MvPolynomial (Fin 3) (ZMod 2)} (hf : f.IsHomogeneous 4) (a : ZMod 2) :
    Nat.card {v : Fin 4 → F // eqn a f v} =
      Nat.card (points a f F) * (Nat.card F - 1) + 1 := by
  classical
  have hz : eqn a f (0 : Fin 4 → F) := by
    unfold eqn
    have e : (![(0 : Fin 4 → F) 1, (0 : Fin 4 → F) 2, (0 : Fin 4 → F) 3] : Fin 3 → F) = fun _ => 0 := by
      funext i; fin_cases i <;> rfl
    rw [e, aeval_zero' hf]; simp
  have hb : Function.Bijective (fun t : (points a f F × Fˣ) ⊕ Unit =>
      (Sum.elim (fun t : points a f F × Fˣ => ⟨(t.2 : F) • t.1.1.rep,
        (eqn_smul hf a t.2.ne_zero _).mpr t.1.2⟩) (fun _ => ⟨0, hz⟩) t :
        {v : Fin 4 → F // eqn a f v})) := by
    constructor
    · rintro (⟨P, c⟩ | _) (⟨Q, d⟩ | _) h
      · have h' : (c : F) • P.1.rep = (d : F) • Q.1.rep := congrArg Subtype.val h
        have hPQ : P.1 = Q.1 := by
          rw [← P.1.mk_rep, ← Q.1.mk_rep, Projectivization.mk_eq_mk_iff']
          exact ⟨(c : F)⁻¹ * d, by rw [mul_smul, ← h', smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]⟩
        have hPQ' : P = Q := Subtype.ext hPQ
        subst hPQ'
        have : (c : F) = d := smul_left_injective F P.1.rep_nonzero h'
        rw [Units.ext this]
      · have h' : (c : F) • P.1.rep = 0 := congrArg Subtype.val h
        exact absurd h' (smul_ne_zero c.ne_zero P.1.rep_nonzero)
      · have h' : 0 = (d : F) • Q.1.rep := congrArg Subtype.val h
        exact absurd h'.symm (smul_ne_zero d.ne_zero Q.1.rep_nonzero)
      · rfl
    · rintro ⟨v, hv⟩
      by_cases h0 : v = 0
      · exact ⟨Sum.inr (), Subtype.ext h0.symm⟩
      · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F v h0
        have hc' : (Projectivization.mk F v h0).rep = (c : F) • v := hc.symm
        refine ⟨Sum.inl (⟨Projectivization.mk F v h0, ?_⟩, c⁻¹), Subtype.ext ?_⟩
        · change eqn a f (Projectivization.mk F v h0).rep
          rw [hc']; exact (eqn_smul hf a c.ne_zero v).mpr hv
        · change ((c⁻¹ : Fˣ) : F) • (Projectivization.mk F v h0).rep = v
          rw [hc', smul_smul, Units.inv_mul, one_smul]
  have := Nat.card_congr (Equiv.ofBijective _ hb)
  rw [← this, Nat.card_sum, Nat.card_prod, Nat.card_units]
  simp

lemma cone_chart {f : MvPolynomial (Fin 3) (ZMod 2)} (hf : f.IsHomogeneous 4) (a : ZMod 2) :
    Nat.card {v : Fin 4 → F // eqn a f v} =
      Nat.card F ^ 2 + (Nat.card F - 1) * Nat.card (S a f F) := by
  classical
  have hsurj := (Finite.injective_iff_surjective.mp (pow4_inj (F := F)))
  choose r hr using hsurj
  have hr' : ∀ c, r c ^ 4 = c := hr
  have hb : Function.Bijective (fun t : (F × F) ⊕ (Fˣ × S a f F) =>
      (Sum.elim (fun t : F × F => ⟨![r (MvPolynomial.aeval ![t.1, t.2, 0] f), t.1, t.2, 0], by
          simp [eqn, hr']⟩)
        (fun t : Fˣ × S a f F => ⟨(t.1 : F) • ![t.2.1.1, t.2.1.2.1, t.2.1.2.2, 1],
          (eqn_smul hf a t.1.ne_zero _).mpr (by
            have := t.2.2
            simpa [eqn, L] using this)⟩) t :
        {v : Fin 4 → F // eqn a f v})) := by
    constructor
    · rintro (⟨y, z⟩ | ⟨c, ⟨x, y, z⟩, hs⟩) (⟨y', z'⟩ | ⟨c', ⟨x', y', z'⟩, hs'⟩) h
      · have h' := congrArg Subtype.val h
        have h1 : y = y' := congrFun h' 1
        have h2 : z = z' := congrFun h' 2
        rw [h1, h2]
      · have h' := congrFun (congrArg Subtype.val h) 3
        have h3 : (0 : F) = c' * 1 := h'
        exact absurd (by rw [h3, mul_one]) c'.ne_zero
      · have h' := congrFun (congrArg Subtype.val h) 3
        have h3 : (c : F) * 1 = 0 := h'
        exact absurd (by rw [← h3, mul_one]) c.ne_zero
      · have h' := congrArg Subtype.val h
        have h3 : (c : F) * 1 = c' * 1 := congrFun h' 3
        have hc : c = c' := Units.ext (by simpa using h3)
        subst hc
        have e0 : (c : F) * x = c * x' := congrFun h' 0
        have e1 : (c : F) * y = c * y' := congrFun h' 1
        have e2 : (c : F) * z = c * z' := congrFun h' 2
        have e0' := mul_left_cancel₀ c.ne_zero e0
        have e1' := mul_left_cancel₀ c.ne_zero e1
        have e2' := mul_left_cancel₀ c.ne_zero e2
        subst e0' e1' e2'
        rfl
    · rintro ⟨v, hv⟩
      by_cases h0 : v 3 = 0
      · refine ⟨Sum.inl (v 1, v 2), Subtype.ext ?_⟩
        have hv0 : v 0 = r (MvPolynomial.aeval ![v 1, v 2, 0] f) := by
          apply pow4_inj
          change v 0 ^ 4 = r _ ^ 4
          rw [hr']
          unfold eqn at hv
          rw [h0] at hv
          rw [← hv]; ring
        funext i
        fin_cases i
        · exact hv0.symm
        · rfl
        · rfl
        · exact h0.symm
      · have hv' : v = v 3 • ![(v 3)⁻¹ * v 0, (v 3)⁻¹ * v 1, (v 3)⁻¹ * v 2, 1] := by
          funext i; fin_cases i <;> simp [h0]
        have hs : eqn a f ![(v 3)⁻¹ * v 0, (v 3)⁻¹ * v 1, (v 3)⁻¹ * v 2, 1] := by
          rw [hv'] at hv
          exact (eqn_smul hf a h0 _).mp hv
        refine ⟨Sum.inr (Units.mk0 _ h0, ⟨((v 3)⁻¹ * v 0, (v 3)⁻¹ * v 1, (v 3)⁻¹ * v 2), ?_⟩),
          Subtype.ext hv'.symm⟩
        simpa [eqn, L] using hs
  have := Nat.card_congr (Equiv.ofBijective _ hb)
  rw [← this, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_units, sq]

lemma count {f : MvPolynomial (Fin 3) (ZMod 2)} (hf : f.IsHomogeneous 4) (a : ZMod 2) :
    Nat.card (points a f F) = Nat.card F + 1 + Nat.card (S a f F) := by
  have h := (cone_proj (F := F) hf a).symm.trans (cone_chart hf a)
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨t, ht⟩ : ∃ t, Nat.card F = t + 1 := ⟨Nat.card F - 1, by omega⟩
  rw [ht, Nat.add_sub_cancel] at h
  rw [ht]
  have ht0 : 0 < t := by omega
  apply Nat.eq_of_mul_eq_mul_right ht0
  nlinarith

lemma S_bij (f : MvPolynomial (Fin 3) (ZMod 2)) (a : ZMod 2) (hL : Function.Bijective (L a : F → F)) :
    Nat.card (S a f F) = Nat.card F ^ 2 := by
  have hb : Function.Bijective (fun s : S a f F => s.1.2) := by
    constructor
    · rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩ (rfl : y = y')
      have : x = x' := hL.1 (h.trans h'.symm)
      subst this; rfl
    · rintro ⟨y, z⟩
      obtain ⟨x, hx⟩ := hL.2 (MvPolynomial.aeval ![y, z, 1] f)
      exact ⟨⟨(x, y, z), hx⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_prod, sq]

lemma S_even (f : MvPolynomial (Fin 3) (ZMod 2)) (a : ZMod 2) (hF : Even (Nat.card F)) :
    Even (Nat.card (S a f F)) := by
  classical
  by_cases hk : ∀ z : F, L a z = 0 → z = 0
  · have hinj : Function.Injective (L a : F → F) := by
      intro x y h
      have h1 : L a (x + y) = 0 := by
        rw [L_add, h]; linear_combination L a y * (two0 : (2 : F) = 0)
      linear_combination hk _ h1 - y * (two0 : (2 : F) = 0)
    rw [S_bij f a (Finite.injective_iff_bijective.mp hinj)]
    exact hF.pow_of_ne_zero two_ne_zero
  · push Not at hk
    obtain ⟨z, hz, hz0⟩ := hk
    haveI : Fintype (S a f F) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← ZMod.natCast_eq_zero_iff_even]
    have h := Finset.sum_involution (s := (Finset.univ : Finset (S a f F))) (f := fun _ => (1 : ZMod 2))
      (fun s _ => ⟨(s.1.1 + z, s.1.2), by
        change L a (s.1.1 + z) = _
        rw [L_add, hz, add_zero]; exact s.2⟩)
      (fun _ _ => by decide)
      (fun s _ _ h => hz0 (by
        have h1 : s.1.1 + z = s.1.1 := congrArg (fun t : S a f F => t.1.1) h
        simpa using h1))
      (fun _ _ => Finset.mem_univ _)
      (fun s _ => by
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        change s.1.1 + z + z = s.1.1
        linear_combination z * (two0 : (2 : F) = 0))
    simpa using h

lemma L_bij {m : ℕ} (hq : Fintype.card F = 2 ^ m) (h3 : ¬ 3 ∣ m) :
    Function.Bijective (L 1 : F → F) := by
  have h2 : (2 : F) = 0 := two0
  apply Finite.injective_iff_bijective.mp
  have hker : ∀ z : F, L 1 z = 0 → z = 0 := by
    intro z hz
    unfold L at hz
    rw [map_one, one_mul] at hz
    by_contra hz0
    have hc : z ^ 3 + z + 1 = 0 :=
      (mul_eq_zero.mp (show z * (z ^ 3 + z + 1) = 0 by linear_combination hz)).resolve_left hz0
    have h8 : z ^ 2 ^ 3 = z := by
      linear_combination (z ^ 5 - z ^ 3 - z ^ 2 + z) * hc + (z ^ 3 - z) * h2
    have hm : z ^ 2 ^ m = z := by rw [← hq]; exact FiniteField.pow_card z
    have it : ∀ k : ℕ, z ^ 2 ^ (3 * k) = z := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h8]
    have hz2 : z ^ 2 = z ∨ z ^ 4 = z := by
      have hdm := Nat.div_add_mod m 3
      have hlt := Nat.mod_lt m (show 0 < 3 by norm_num)
      have hne : m % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      rw [← hdm, pow_add, pow_mul, it] at hm
      rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h | h <;> rw [h] at hm
      · left; simpa using hm
      · right; simpa using hm
    have hone : (1 : F) = 0 := by
      rcases hz2 with h | h
      · have h1 : z = 1 := mul_left_cancel₀ hz0 (by linear_combination h)
        rw [h1] at hc; linear_combination hc - h2
      · have h1 : z ^ 3 = 1 := mul_left_cancel₀ hz0 (by linear_combination h)
        have h5 : z = 0 := by linear_combination hc - h1 - h2
        exact absurd h5 hz0
    exact one_ne_zero hone
  intro x y h
  have h1 : L 1 (x + y) = 0 := by
    rw [L_add, h]; linear_combination L 1 y * h2
  linear_combination hker _ h1 - y * h2

end K3202788

open K3202788 in
theorem OMA.solution : type_of% @OMA.S_mo_202788_c2.main := by
  intro f hf F _ _ _ m hq
  have hF : Even (Nat.card F) := by
    rw [Nat.card_eq_fintype_card, hq]
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hm : m ≠ 0 := by rintro rfl; rw [hq] at h1; simp at h1
    exact even_two.pow_of_ne_zero hm
  refine ⟨fun h3 => ?_, fun a => ?_⟩
  · rw [count hf 1, S_bij f 1 (L_bij hq h3),
      Projectivization.card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun F)]
    simp [Finset.sum_range_succ]; ring
  · rw [count hf a]
    exact (hF.add_one).add_even (S_even f a hF)
