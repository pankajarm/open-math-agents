import OMAStatements.S_mo_298794_c2
import Mathlib

namespace P1Syn
open OMA.S_mo_298794_c2 LaurentPolynomial

variable {k : Type} [Field k]

theorem coef_CT (r : k) (n m : ℤ) : (C r * T n : LaurentPolynomial k).coeff m = if n = m then r else 0 := by
  rw [← single_eq_C_mul_T]
  exact Finsupp.single_apply

/-- Elements of an adjoin of monomials with exponents in an additive submonoid have support in it. -/
theorem supp_adjoin (S : AddSubmonoid ℤ) (s : Set (LaurentPolynomial k))
    (hs : ∀ f ∈ s, ∃ n ∈ S, f = T n) {f : LaurentPolynomial k} (hf : f ∈ Algebra.adjoin k s) :
    ∀ m ∉ S, f.coeff m = 0 := by
  classical
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hs x hx
    intro m hm
    rw [T_apply, if_neg]
    rintro rfl; exact hm hn
  | algebraMap r =>
    intro m hm
    have : (algebraMap k (LaurentPolynomial k) r) = C r := rfl
    rw [this, C_apply, if_neg]
    rintro rfl; exact hm S.zero_mem
  | add x y _ _ hx hy =>
    intro m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx m hm, hy m hm, add_zero]
  | mul x y _ _ hx hy =>
    intro m hm
    by_contra h
    have h1 := AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.mpr h)
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp h1
    have ha' : a ∈ S := by
      by_contra hc; exact Finsupp.mem_support_iff.mp ha (hx a hc)
    have hb' : b ∈ S := by
      by_contra hc; exact Finsupp.mem_support_iff.mp hb (hy b hc)
    exact hm (S.add_mem ha' hb')

def S0 : AddSubmonoid ℤ where
  carrier := {n | n = 0 ∨ 2 ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ 2 ≤ a at ha
    change b = 0 ∨ 2 ≤ b at hb
    change a + b = 0 ∨ 2 ≤ a + b
    omega

def S1 : AddSubmonoid ℤ where
  carrier := {n | n ≤ 0}
  zero_mem' := le_refl (0 : ℤ)
  add_mem' := by
    intro a b ha hb
    change a ≤ 0 at ha
    change b ≤ 0 at hb
    change a + b ≤ 0
    omega

theorem coef0 {f : LaurentPolynomial k} (hf : f ∈ A₀ k) {m : ℤ} (h : ¬ (m = 0 ∨ 2 ≤ m)) : f.coeff m = 0 :=
  supp_adjoin S0 _ (by
    rintro _ (rfl | rfl)
    · exact ⟨2, Or.inr (by norm_num), rfl⟩
    · exact ⟨3, Or.inr (by norm_num), rfl⟩) hf m h

theorem coef1 {f : LaurentPolynomial k} (hf : f ∈ A₁ k) {m : ℤ} (h : ¬ m ≤ 0) : f.coeff m = 0 :=
  supp_adjoin S1 _ (by
    rintro _ rfl
    exact ⟨-1, by change (-1 : ℤ) ≤ 0; norm_num, rfl⟩) hf m h

theorem C_mem (A : Subalgebra k (LaurentPolynomial k)) (r : k) : C r ∈ A := A.algebraMap_mem r

theorem T_mem0 {n : ℕ} (hn : n ≠ 1) : (T (n : ℤ) : LaurentPolynomial k) ∈ A₀ k := by
  have h2 : (T 2 : LaurentPolynomial k) ∈ A₀ k := Algebra.subset_adjoin (by simp)
  have h3 : (T 3 : LaurentPolynomial k) ∈ A₀ k := Algebra.subset_adjoin (by simp)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, n = a * 2 + b * 3 := by
    rcases Nat.even_or_odd' n with ⟨c, h | h⟩
    · exact ⟨c, 0, by omega⟩
    · exact ⟨c - 1, 1, by omega⟩
  have : (T (n : ℤ) : LaurentPolynomial k) = T 2 ^ a * T 3 ^ b := by
    rw [T_pow, T_pow, ← T_add, hab]; push_cast; rfl
  rw [this]
  exact mul_mem (pow_mem h2 a) (pow_mem h3 b)

theorem T_mem1 (n : ℕ) : (T (-(n : ℤ)) : LaurentPolynomial k) ∈ A₁ k := by
  have h : (T (-1) : LaurentPolynomial k) ∈ A₁ k := Algebra.subset_adjoin (by simp)
  have : (T (-(n : ℤ)) : LaurentPolynomial k) = T (-1) ^ n := by
    rw [T_pow]; congr 1; ring
  rw [this]; exact pow_mem h n

theorem decomp (c : LaurentPolynomial k) :
    ∃ c0 ∈ A₀ k, ∃ c1 ∈ A₁ k, ∃ a : k, c = c0 - c1 + C a * T 1 := by
  induction c using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨x0, h0, x1, h1, a, rfl⟩ := hx
    obtain ⟨y0, h0', y1, h1', b, rfl⟩ := hy
    exact ⟨x0 + y0, add_mem h0 h0', x1 + y1, add_mem h1 h1', a + b, by rw [map_add]; ring⟩
  | C_mul_T n r =>
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · by_cases hm : m = 1
      · exact ⟨0, zero_mem _, 0, zero_mem _, r, by rw [hm]; simp⟩
      · exact ⟨_, mul_mem (C_mem _ r) (T_mem0 hm), 0, zero_mem _, 0, by simp⟩
    · exact ⟨0, zero_mem _, _, neg_mem (mul_mem (C_mem _ r) (T_mem1 m)), 0, by simp⟩

theorem inter {f : LaurentPolynomial k} (h0 : f ∈ A₀ k) (h1 : f ∈ A₁ k) : f = C (f.coeff 0) := by
  ext m
  rw [C_apply]
  split_ifs with h
  · rw [h]
  · rcases lt_or_gt_of_ne h with h | h
    · exact coef0 h0 (by omega)
    · exact coef1 h1 (by omega)

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem charL : CharP (LaurentPolynomial k) p :=
  charP_of_injective_algebraMap (algebraMap k _).injective p

theorem CT_pow (a : k) : (C a * T 1 : LaurentPolynomial k) ^ p = C (a ^ p) * T (p : ℤ) := by
  rw [mul_pow, ← map_pow, T_pow, mul_one]

theorem B_mem {z : LaurentPolynomial k × LaurentPolynomial k × LaurentPolynomial k} :
    z ∈ B1 p k ↔ ∃ b₀ ∈ A₀ k, ∃ b₁ ∈ A₁ k, z = (b₀ - b₁, b₀ ^ p, b₁ ^ p) := by
  have := charL (k := k) p
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp [hp.out.ne_zero]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', rfl⟩ := hy
      refine ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', ?_⟩
      rw [add_pow_char, add_pow_char, Prod.mk_add_mk, Prod.mk_add_mk]
      congr 1; ring
    | neg x _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      refine ⟨-a, neg_mem ha, -b, neg_mem hb, ?_⟩
      have e : ∀ u : LaurentPolynomial k, (-u) ^ p = -(u ^ p) := by
        intro u
        have h := sub_pow_char (p := p) (0 : LaurentPolynomial k) u
        rwa [zero_pow hp.out.ne_zero, zero_sub, zero_sub] at h
      rw [e, e, Prod.neg_mk, Prod.neg_mk]
      congr 1; ring
  · exact fun h => AddSubgroup.subset_closure h

noncomputable def toZ : k →+ Z1 p k where
  toFun a := ⟨(C a * T 1, C (a ^ p) * T (p : ℤ), 0),
    mul_mem (C_mem _ _) (T_mem0 hp.out.one_lt.ne'), zero_mem _, by
      change (C a * T 1 : LaurentPolynomial k) ^ p = C (a ^ p) * T (p : ℤ) - 0
      rw [CT_pow, sub_zero]⟩
  map_zero' := by
    apply Subtype.ext
    simp [hp.out.ne_zero]
  map_add' a b := by
    apply Subtype.ext
    change (_, _, _) = ((_, _, _) : LaurentPolynomial k × LaurentPolynomial k × LaurentPolynomial k) + (_, _, _)
    rw [add_pow_char, map_add, map_add, Prod.mk_add_mk, Prod.mk_add_mk, add_mul, add_mul, add_zero]

noncomputable def toH : k →+ H1 p k := (QuotientAddGroup.mk' _).comp (toZ p)

theorem toH_inj : Function.Injective (toH (k := k) p) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := (QuotientAddGroup.eq_zero_iff (toZ p a)).mp ha
  rw [AddSubgroup.mem_addSubgroupOf, B_mem] at h
  obtain ⟨b0, h0, b1, h1, e⟩ := h
  have e1 : (C a * T 1 : LaurentPolynomial k) = b0 - b1 := congrArg Prod.fst e
  have := congrArg (fun f : LaurentPolynomial k => f.coeff 1) e1
  simp only [coef_CT, if_true, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at this
  rw [this, coef0 h0 (by norm_num), coef1 h1 (by norm_num), sub_zero]

theorem toH_surj [PerfectRing k p] : Function.Surjective (toH (k := k) p) := by
  have := charL (k := k) p
  intro z
  obtain ⟨⟨⟨c, s0, s1⟩, hs0, hs1, hc⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
  simp only at hs0 hs1 hc
  obtain ⟨c0, h0, c1, h1, a, rfl⟩ := decomp c
  rw [add_pow_char, sub_pow_char, CT_pow] at hc
  have hT : C (a ^ p) * T (p : ℤ) ∈ A₀ k := mul_mem (C_mem _ _) (T_mem0 hp.out.one_lt.ne')
  have hq : s0 - c0 ^ p - C (a ^ p) * T (p : ℤ) = s1 - c1 ^ p := by linear_combination -hc
  have hq0 : s1 - c1 ^ p ∈ A₀ k := by
    rw [← hq]; exact sub_mem (sub_mem hs0 (pow_mem h0 p)) hT
  have hq1 := inter hq0 (sub_mem hs1 (pow_mem h1 p))
  obtain ⟨r, hr⟩ := surjective_frobenius k p ((s1 - c1 ^ p).coeff 0)
  rw [frobenius_def] at hr
  rw [← hr] at hq1
  refine ⟨a, ?_⟩
  refine QuotientAddGroup.eq.mpr ?_
  rw [AddSubgroup.mem_addSubgroupOf, B_mem]
  refine ⟨c0 + C r, add_mem h0 (C_mem _ r), c1 + C r, add_mem h1 (C_mem _ r), ?_⟩
  change -((C a * T 1, C (a ^ p) * T (p : ℤ), 0) :
    LaurentPolynomial k × LaurentPolynomial k × LaurentPolynomial k) + (_, s0, s1) = _
  rw [add_pow_char, add_pow_char, ← map_pow, ← hq1, Prod.neg_mk, Prod.neg_mk, Prod.mk_add_mk, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; ring
  · simp only; linear_combination hq
  · simp only; ring

end P1Syn

open P1Syn OMA.S_mo_298794_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_298794_c2.main := by
  intro p _ k _ _ _
  let e : k ≃+ H1 p k := AddEquiv.ofBijective (toH p) ⟨toH_inj p, toH_surj p⟩
  refine ⟨⟨e⟩, e.toEquiv.finite_iff.symm, fun _ => ?_⟩
  have : Infinite k := IsAlgClosed.instInfinite
  exact e.toEquiv.infinite_iff.mp this
