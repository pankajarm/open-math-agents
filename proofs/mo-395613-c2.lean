import OMAStatements.S_mo_395613_c2
import Mathlib

namespace MO395613
open OMA.S_mo_395613_c2

lemma col {p : ℕ} [Fact p.Prime] (t : Fin 2 → ZMod p) (ht : t ≠ 0) :
    ∃ A : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p), A ![1, 0] = t := by
  have : ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), IsUnit M.det ∧ M.mulVec ![1, 0] = t := by
    by_cases h : t 0 = 0
    · have h1 : t 1 ≠ 0 := fun h1 => ht (by ext i; fin_cases i <;> simp [h, h1])
      refine ⟨!![0, 1; t 1, 0], ?_, ?_⟩
      · simp [Matrix.det_fin_two, h1]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
    · refine ⟨!![t 0, 0; t 1, 1], ?_, ?_⟩
      · simp [Matrix.det_fin_two, h]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨M, hM, h⟩ := this
  exact ⟨Matrix.toLin'OfInv (M := M⁻¹) (M' := M) (Matrix.nonsing_inv_mul _ hM) (Matrix.mul_nonsing_inv _ hM), h⟩

lemma trans {p : ℕ} [Fact p.Prime] {T : Type} [AddCommGroup T] (e : T ≃+ (Fin 2 → ZMod p)) (s t : T)
    (hs : s ≠ 0) (ht : t ≠ 0) : ∃ A : T ≃+ T, A s = t := by
  obtain ⟨A, hA⟩ := col (e s) (by simpa using hs)
  obtain ⟨B, hB⟩ := col (e t) (by simpa using ht)
  refine ⟨((e.trans (A.symm.trans B).toAddEquiv).trans e.symm), ?_⟩
  change e.symm (B (A.symm (e s))) = t
  rw [← hA, A.symm_apply_apply, hB, e.symm_apply_apply]

end MO395613

open MO395613 OMA.S_mo_395613_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_395613_c2.main := by
  intro p hp hp2 G E _ _ _ ⟨e⟩ hG g hg ⟨Q, hQ⟩
  have : Fact p.Prime := ⟨hp⟩
  have mem : ∀ x : E, x ∈ tors E p ↔ p • x = 0 := fun x => Iff.rfl
  have diff : ∀ x y : E, p • x = g → p • y = g → x - y ∈ tors E p := fun x y hx hy => by
    rw [mem, smul_sub, hx, hy, sub_self]
  have mv : ∀ (σ : G) (x : E), p • x = g → p • (σ • x) = g := fun σ x hx => by
    rw [← smul_comm σ p x, hx, hg]
  have mt : ∀ (σ : G) (x : E), x ∈ tors E p → σ • x ∈ tors E p := fun σ x hx => by
    rw [mem] at hx ⊢; rw [← smul_comm σ p x, hx, smul_zero]
  have two : ∀ x : E, x ∈ tors E p → x + x = 0 → x = 0 := fun x hx h => by
    have h2 : (2 : ℕ) • x = 0 := by rw [two_nsmul]; exact h
    have a := addOrderOf_dvd_of_nsmul_eq_zero h2
    have b := addOrderOf_dvd_of_nsmul_eq_zero ((mem x).1 hx)
    have c := Nat.dvd_gcd a b
    rw [(Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)] at c
    exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 c)
  constructor
  · rintro hF ⟨R, hR, hpR⟩
    let x : tors E p := e.symm ![1, 0]
    have hx : (x : E) ≠ 0 := by
      intro h
      have : x = 0 := Subtype.ext h
      have := (AddEquiv.symm_apply_eq e).1 this
      have := congrFun this 0
      simp at this
    obtain ⟨σ, -, h⟩ := hF (AddEquiv.refl _) R (R + x) hpR (by rw [smul_add, hpR, (mem _).1 x.2, add_zero])
    rw [hR] at h
    exact hx (by simpa using h.symm)
  · intro hR
    by_cases hK : ∃ κ : G, (∀ x ∈ tors E p, κ • x = x) ∧ κ • Q ≠ Q
    · obtain ⟨κ, h1, h2⟩ := hK
      -- every translation is realised
      have tr : ∀ t ∈ tors E p, ∃ ρ : G, (∀ x ∈ tors E p, ρ • x = x) ∧ ρ • Q = Q + t := by
        intro t ht
        by_cases h0 : t = 0
        · exact ⟨1, fun x _ => one_smul _ x, by rw [one_smul, h0, add_zero]⟩
        have hs : κ • Q - Q ∈ tors E p := diff _ _ (mv κ Q hQ) hQ
        obtain ⟨A, hA⟩ := trans e ⟨_, hs⟩ ⟨t, ht⟩ (fun h => h2 (sub_eq_zero.1 (congrArg Subtype.val h)))
          (fun h => h0 (congrArg Subtype.val h))
        obtain ⟨τ, hτ⟩ := hG A
        have hτ1 := hτ ⟨_, hs⟩
        rw [hA] at hτ1
        refine ⟨τ * κ * τ⁻¹, fun x hx => ?_, ?_⟩
        · rw [mul_smul, mul_smul, h1 _ (mt _ _ hx), smul_inv_smul]
        · have hu : τ⁻¹ • Q - Q ∈ tors E p := diff _ _ (mv _ Q hQ) hQ
          have e1 : κ • (τ⁻¹ • Q) = τ⁻¹ • Q + (κ • Q - Q) := by
            have := h1 _ hu
            rw [smul_sub] at this
            rw [sub_eq_iff_eq_add.1 this]; abel
          rw [mul_smul, mul_smul, e1, smul_add, smul_inv_smul, hτ1]
      intro A Q1 Q2 hQ1 hQ2
      obtain ⟨σ, hσ⟩ := hG A
      have hd : σ⁻¹ • (Q2 - σ • Q1) ∈ tors E p := mt _ _ (diff _ _ hQ2 (mv _ _ hQ1))
      obtain ⟨ρ, r1, r2⟩ := tr _ hd
      refine ⟨σ * ρ, fun x => by rw [mul_smul, r1 _ x.2, hσ], ?_⟩
      have e1 : ρ • Q1 = Q1 + σ⁻¹ • (Q2 - σ • Q1) := by
        have := r1 _ (diff _ _ hQ1 hQ)
        rw [smul_sub, r2] at this
        rw [sub_eq_iff_eq_add.1 this]; abel
      rw [mul_smul, e1, smul_add, smul_inv_smul]; abel
    · exfalso
      push Not at hK
      obtain ⟨σ, hσ⟩ := hG (AddEquiv.neg _)
      have hσ' : ∀ x ∈ tors E p, σ • x = -x := fun x hx => hσ ⟨x, hx⟩
      have hs : σ • Q - Q ∈ tors E p := diff _ _ (mv _ _ hQ) hQ
      -- half of the cocycle value
      obtain ⟨w, hw, hw2⟩ : ∃ w ∈ tors E p, w + w = σ • Q - Q := by
        have hodd : ∃ k, p = 2 * k + 1 := hp.odd_of_ne_two hp2
        obtain ⟨k, hk⟩ := hodd
        refine ⟨(k + 1) • (σ • Q - Q), AddSubgroup.nsmul_mem _ hs _, ?_⟩
        rw [← add_smul, show k + 1 + (k + 1) = p + 1 by omega, add_smul, (mem _).1 hs, zero_add, one_smul]
      have R1 : σ • (Q + w) = Q + w := by
        rw [smul_add, hσ' w hw, sub_eq_iff_eq_add.1 hw2.symm]; abel
      have pR : p • (Q + w) = g := by rw [smul_add, hQ, (mem _).1 hw, add_zero]
      refine hR ⟨Q + w, fun τ => ?_, pR⟩
      have key : (τ⁻¹ * σ * τ * σ⁻¹) • (Q + w) = Q + w := by
        have kx : ∀ x ∈ tors E p, (τ⁻¹ * σ * τ * σ⁻¹) • x = x := fun x hx => by
          have h1 : σ⁻¹ • x = -x := by rw [inv_smul_eq_iff, smul_neg, hσ' x hx, neg_neg]
          rw [mul_smul, mul_smul, mul_smul, h1, hσ' _ (mt _ _ (neg_mem hx)), smul_neg, smul_neg, smul_neg, neg_neg,
            inv_smul_smul]
        rw [smul_add, hK _ kx, kx w hw]
      have s1 : σ⁻¹ • (Q + w) = Q + w := by rw [inv_smul_eq_iff, R1]
      rw [mul_smul, mul_smul, mul_smul, s1, inv_smul_eq_iff] at key
      have hu : τ • (Q + w) - (Q + w) ∈ tors E p := diff _ _ (mv _ _ pR) pR
      have h3 := hσ' _ hu
      rw [smul_sub, key, R1] at h3
      exact sub_eq_zero.1 (two _ hu (eq_neg_iff_add_eq_zero.1 h3))
