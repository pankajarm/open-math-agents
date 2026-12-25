import OMAStatements.S_mo_415101
import Mathlib

namespace OMA_H_S

open Polynomial OMA.S_mo_415101

variable {k : Type} [Field k]

theorem assoc3 (b c : k[X]) (h : b ^ 3 + c ^ 3 = 0) : ∃ r : k, b = C r * c := by
  have h' : b ^ 3 = -(c ^ 3) := eq_neg_of_add_eq_zero_left h
  have h1 : b ∣ c := by
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff (n := 3) (by norm_num), h']
    exact neg_dvd.2 dvd_rfl
  have h2 : c ∣ b := by
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff (n := 3) (by norm_num), h']
    exact dvd_neg.2 dvd_rfl
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h2 h1
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.1 u.isUnit
  exact ⟨r, by rw [hr, ← hu, mul_comm]⟩

theorem curve (h3 : (3 : k) ≠ 0) (a b c : k[X]) (h : a ^ 3 + b ^ 3 + c ^ 3 = 0) :
    ∃ (g : k[X]) (u v w : k), a = C u * g ∧ b = C v * g ∧ c = C w * g := by
  by_cases ha : a = 0
  · subst ha
    obtain ⟨r, hr⟩ := assoc3 b c (by simpa using h)
    exact ⟨c, 0, r, 1, by simp, hr, by simp⟩
  by_cases hb : b = 0
  · subst hb
    obtain ⟨r, hr⟩ := assoc3 a c (by simpa using h)
    exact ⟨c, r, 0, 1, hr, by simp, by simp⟩
  by_cases hc : c = 0
  · subst hc
    obtain ⟨r, hr⟩ := assoc3 a b (by simpa using h)
    exact ⟨b, r, 1, 0, hr, by simp, by simp⟩
  have hflt := fermatLastTheoremWith'_polynomial (k := k) (n := 3) le_rfl (by simpa using h3)
  obtain ⟨d, a', b', c', ⟨e1, e2, e3⟩, u1, u2, u3⟩ := hflt a b (-c) ha hb (neg_ne_zero.2 hc)
    (by linear_combination h)
  obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.1 u1
  obtain ⟨v, _, hv⟩ := Polynomial.isUnit_iff.1 u2
  obtain ⟨w, _, hw⟩ := Polynomial.isUnit_iff.1 u3
  refine ⟨d, u, v, -w, ?_, ?_, ?_⟩
  · rw [hu]; exact e1
  · rw [hv]; exact e2
  · rw [map_neg, hw, neg_mul, ← e3, neg_neg]

theorem hm : (chart k).Monic := monic_X_pow_add_C _ (by norm_num)

theorem deg : (chart k).natDegree = 3 := natDegree_X_pow_add_C

theorem irr (h3 : (3 : k) ≠ 0) : Irreducible (chart k) := by
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [deg]; norm_num) (by rw [deg])]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [mem_roots hm.ne_zero, IsRoot.def] at hr
  simp only [chart, eval_add, eval_pow, eval_X, eval_C] at hr
  have h3' : (3 : k[X][X]) ≠ 0 := by
    have : (3 : k[X][X]) = C (C (3:k)) := by simp only [map_ofNat]
    rw [this, Ne, C_eq_zero, C_eq_zero]; exact h3
  have hd := congrArg derivative hr
  simp only [derivative_add, derivative_pow, derivative_X, derivative_C, add_zero, mul_one, derivative_zero] at hd
  have hd' : r ^ 2 * derivative r + X ^ 2 = 0 := by
    have : (3 : k[X][X]) * (r ^ 2 * derivative r + X ^ 2) = 0 := by
      have e : (C ((3:ℕ) : k[X]) : k[X][X]) = 3 := by simp only [Nat.cast_ofNat, map_ofNat]
      rw [e] at hd
      simp only [show (3:ℕ) - 1 = 2 from rfl] at hd
      linear_combination hd
    exact (mul_eq_zero.1 this).resolve_left h3'
  have h1 : r ^ 2 ∣ X ^ 2 := ⟨-derivative r, by linear_combination hd'⟩
  have h2 : r ∣ X := (IsIntegrallyClosed.pow_dvd_pow_iff (by norm_num)).1 h1
  have h4 : r ∣ C (X ^ 3) := by
    have : C (X ^ 3) = -(r ^ 3) - X ^ 3 := by linear_combination hr
    rw [this]
    exact dvd_sub (dvd_neg.2 (dvd_pow_self r (by norm_num))) (dvd_pow h2 (by norm_num))
  have h5 := natDegree_le_of_dvd h4 (by simp [X_ne_zero])
  rw [natDegree_C] at h5
  have h6 : (r ^ 3).natDegree = 3 := by
    have : r ^ 3 = -(X ^ 3 + C (X ^ 3)) := by linear_combination hr
    rw [this, natDegree_neg, natDegree_X_pow_add_C]
  rw [natDegree_pow] at h6
  omega

theorem reg (h3 : (3 : k) ≠ 0) : RingTheory.Sequence.IsRegular (AdjoinRoot (chart k))
    [(C X : Polynomial (Polynomial k)), X] := by
  let b := (AdjoinRoot.powerBasis' (hm (k := k))).basis
  haveI : Module.Free k[X][X] (AdjoinRoot (chart k)) := Module.Free.of_basis b
  have hx : Prime (C X : k[X][X]) := prime_C_iff.2 prime_X
  have hmem : ∀ z : AdjoinRoot (chart k), (∀ i, (C X : k[X][X]) ∣ b.repr z i) →
      ∃ z', z = (C X : k[X][X]) • z' := by
    intro z hz
    choose f hf using hz
    refine ⟨∑ i, f i • b i, ?_⟩
    conv_lhs => rw [← b.sum_repr z]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hf i, mul_smul]
  have hI : Ideal.ofList [(C X : k[X][X])] = Ideal.span {C X} := by simp [Ideal.ofList]
  refine ⟨⟨fun i hi => ?_⟩, ?_⟩
  · rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro z hz
    match i, hi with
    | 0, _ =>
      simp only [List.take_zero, Ideal.ofList_nil, Submodule.bot_smul, Submodule.mem_bot,
        List.getElem_cons_zero] at hz ⊢
      exact (smul_eq_zero.1 hz).resolve_left hx.ne_zero
    | 1, _ =>
      simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ, List.getElem_cons_zero,
        hI, Submodule.ideal_span_singleton_smul] at hz ⊢
      obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
      obtain ⟨z', hz'⟩ := hmem z (fun j => by
        have e := congrArg (fun t => b.repr t j) hw
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at e
        refine (hx.dvd_or_dvd (a := X) ⟨_, e.symm⟩).resolve_left ?_
        rw [C_dvd_iff_dvd_coeff]
        intro h
        have := h 1
        rw [coeff_X_one] at this
        exact not_isUnit_X (isUnit_of_dvd_one this))
      rw [hz']
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · intro h
    have h1 : (1 : AdjoinRoot (chart k)) ∈ Ideal.ofList [(C X : k[X][X]), X] •
        (⊤ : Submodule k[X][X] (AdjoinRoot (chart k))) := h ▸ Submodule.mem_top
    have h0 : 0 < (AdjoinRoot.powerBasis' (hm (k := k))).dim := by
      rw [AdjoinRoot.powerBasis'_dim, deg]; norm_num
    have hb : b ⟨0, h0⟩ = 1 := by simp [b]
    have h2 : ∀ z ∈ Ideal.ofList [(C X : k[X][X]), X] • (⊤ : Submodule k[X][X] (AdjoinRoot (chart k))),
        b.coord ⟨0, h0⟩ z ∈ Ideal.ofList [(C X : k[X][X]), X] := by
      intro z hz
      refine Submodule.smul_induction_on hz (fun r hr n _ => ?_) (fun x y hx hy => ?_)
      · rw [map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
      · rw [map_add]; exact add_mem hx hy
    have h4 := h2 1 h1
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h4
    have hle : Ideal.ofList [(C X : k[X][X]), X] ≤
        RingHom.ker ((evalRingHom (0:k)).comp (evalRingHom (0 : k[X]))) := by
      refine Ideal.span_le.2 fun r hr => ?_
      simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [RingHom.mem_ker]
    have := hle h4
    simp [RingHom.mem_ker] at this

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_415101.main := by
  intro k _ h3
  refine ⟨⟨?_, ?_, ?_, OMA_H_S.reg h3⟩, ?_, ?_, OMA_H_S.curve h3, ?_⟩
  · exact AdjoinRoot.isDomain_of_prime (OMA_H_S.irr h3).prime
  · exact Module.Free.of_basis (AdjoinRoot.powerBasis' OMA_H_S.hm).basis
  · rw [(AdjoinRoot.powerBasis' OMA_H_S.hm).finrank, AdjoinRoot.powerBasis'_dim, OMA_H_S.deg]
  · intro x y z
    simp [h3]
  · intro x y z w s t h
    refine ⟨?_, by simp⟩
    simp only [mul_zero, add_zero]
    linear_combination s ^ 3 * h
  · rintro ⟨a, b, c, s, t, l, m, h, hl, hm, h1, h2, h4, h5, h6, h7⟩
    obtain ⟨g, u, v, w, rfl, rfl, rfl⟩ := OMA_H_S.curve h3 a b c h
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at h1 h2 h4 h5 h6 h7
    have gs : g.eval s ≠ 0 := by
      intro e; rw [e, mul_zero] at h1; exact hl h1.symm
    have gt : g.eval t ≠ 0 := by
      intro e; rw [e, mul_zero] at h5; exact hm h5.symm
    have hv : v = 0 := (mul_eq_zero.1 h6).resolve_right gt
    rw [hv, zero_mul] at h2
    exact hl (neg_eq_zero.1 h2.symm)
