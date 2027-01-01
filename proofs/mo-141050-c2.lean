import OMAStatements.S_mo_141050_c2
import Mathlib

namespace W141050

open OMA.S_mo_141050_c2

theorem uniq {R : Type} [CommRing R] [IsReduced R] (a a' : R) (h2 : a ^ 2 = a' ^ 2)
    (h3 : a ^ 3 = a' ^ 3) : a = a' := by
  have h : (a - a') ^ 3 = 0 := by
    linear_combination (4 : R) * h3 - 3 * a' * h2 - 3 * a * h2
  exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨3, h⟩)

theorem domain (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    SwanSeminormal R := by
  intro b c hbc
  by_cases hb : b = 0
  · subst hb
    have hc : c = 0 := by
      have : c ^ 2 = 0 := by rw [← hbc]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    exact ⟨0, by simp, by simp [hc]⟩
  · set K := FractionRing R
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    have hb' : algebraMap R K b ≠ 0 := by
      intro h; exact hb (hinj (by rw [h, map_zero]))
    set x : K := algebraMap R K c / algebraMap R K b with hx
    have hx2 : x ^ 2 = algebraMap R K b := by
      rw [hx, div_pow, div_eq_iff (pow_ne_zero 2 hb'), ← map_pow, ← map_pow, ← map_mul, ← hbc]
      ring_nf
    have hint : IsIntegral R x := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C b, Polynomial.monic_X_pow_sub_C b (by norm_num), ?_⟩
      simp [Polynomial.eval₂_sub, hx2]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨y, hinj ?_, hinj ?_⟩
    · rw [map_pow, hy, hx2]
    · rw [map_pow, hy, pow_succ, hx2, hx]
      rw [mul_comm]; exact div_mul_cancel₀ _ hb'

theorem invariants (R G : Type) [CommRing R] [IsReduced R] [Group G] [MulSemiringAction G R]
    (hR : SwanSeminormal R) : SwanSeminormal (FixedPoints.subring R G) := by
  intro b c hbc
  have hbc' : (b : R) ^ 3 = (c : R) ^ 2 := by
    have := congrArg Subtype.val hbc
    simpa using this
  obtain ⟨a, ha2, ha3⟩ := hR b c hbc'
  have hfix : ∀ g : G, g • a = a := by
    intro g
    have hb : g • (b : R) = b := b.2 g
    have hc : g • (c : R) = c := c.2 g
    apply uniq
    · rw [← smul_pow', ha2, hb]
    · rw [← smul_pow', ha3, hc]
  refine ⟨⟨a, hfix⟩, ?_, ?_⟩
  · apply Subtype.ext; simpa using ha2
  · apply Subtype.ext; simpa using ha3

theorem node_mem (k : Type) [Field k] (p : Polynomial k × Polynomial k) :
    p ∈ node k ↔ p.1.eval 0 = p.2.eval 0 := by
  simp [node, RingHom.mem_eqLocus]

theorem node_reduced (k : Type) [Field k] : IsReduced (node k) := by
  constructor
  rintro x ⟨n, hn⟩
  have h := congrArg Subtype.val hn
  simp only [SubmonoidClass.coe_pow, ZeroMemClass.coe_zero] at h
  have h1 : (x : Polynomial k × Polynomial k).1 ^ n = 0 := by
    have := congrArg Prod.fst h; simpa using this
  have h2 : (x : Polynomial k × Polynomial k).2 ^ n = 0 := by
    have := congrArg Prod.snd h; simpa using this
  apply Subtype.ext
  exact Prod.ext (IsReduced.eq_zero _ ⟨n, h1⟩) (IsReduced.eq_zero _ ⟨n, h2⟩)

theorem node_semi (k : Type) [Field k] : SwanSeminormal (node k) := by
  intro b c hbc
  have h := congrArg Subtype.val hbc
  simp only [SubmonoidClass.coe_pow] at h
  have h1 : (b : Polynomial k × Polynomial k).1 ^ 3 = (c : Polynomial k × Polynomial k).1 ^ 2 := by
    have := congrArg Prod.fst h; simpa using this
  have h2 : (b : Polynomial k × Polynomial k).2 ^ 3 = (c : Polynomial k × Polynomial k).2 ^ 2 := by
    have := congrArg Prod.snd h; simpa using this
  obtain ⟨a1, ha1, ha1'⟩ := domain (Polynomial k) _ _ h1
  obtain ⟨a2, ha2, ha2'⟩ := domain (Polynomial k) _ _ h2
  have hb := (node_mem k b).mp b.2
  have hc := (node_mem k c).mp c.2
  have hmem : (a1, a2) ∈ node k := by
    rw [node_mem]
    apply uniq
    · have e1 := congrArg (Polynomial.eval 0) ha1
      have e2 := congrArg (Polynomial.eval 0) ha2
      simp only [Polynomial.eval_pow] at e1 e2
      rw [e1, e2, hb]
    · have e1 := congrArg (Polynomial.eval 0) ha1'
      have e2 := congrArg (Polynomial.eval 0) ha2'
      simp only [Polynomial.eval_pow] at e1 e2
      rw [e1, e2, hc]
  refine ⟨⟨(a1, a2), hmem⟩, ?_, ?_⟩
  · apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    exact Prod.ext (by simpa using ha1) (by simpa using ha2)
  · apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    exact Prod.ext (by simpa using ha1') (by simpa using ha2')

end W141050

theorem OMA.solution : type_of% @OMA.S_mo_141050_c2.main :=
  ⟨W141050.domain, W141050.invariants, fun k _ => ⟨W141050.node_reduced k, W141050.node_semi k⟩⟩
