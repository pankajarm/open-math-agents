import OMAStatements.S_mo_341846
import Mathlib

namespace OMA.P341846

open CategoryTheory

theorem cycleType_pow_coprime {n : ℕ} (g : Equiv.Perm (Fin n)) :
    ∀ k : ℕ, Nat.Coprime k (orderOf g) → (g ^ k).cycleType = g.cycleType := by
  induction g using Equiv.Perm.cycle_induction_on with
  | base_one => intro k _; simp
  | base_cycles σ hσ =>
    intro k hk
    have hc : (σ ^ k).IsCycle := hσ.pow_iff.mpr hk
    rw [hc.cycleType, hσ.cycleType, Equiv.Perm.support_pow_coprime hk]
  | induction_disjoint σ τ hd _ hσ hτ =>
    intro k hk
    rw [hd.orderOf] at hk
    have h1 : Nat.Coprime k (orderOf σ) := Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left _ _) hk
    have h2 : Nat.Coprime k (orderOf τ) := Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_right _ _) hk
    rw [hd.commute.mul_pow, (hd.pow_disjoint_pow k k).cycleType_mul, hd.cycleType_mul, hσ k h1,
      hτ k h2]

theorem isConj_pow {n : ℕ} (g : Equiv.Perm (Fin n)) (k : ℕ) (hk : Nat.Coprime k (orderOf g)) :
    IsConj g (g ^ k) :=
  Equiv.Perm.isConj_iff_cycleType_eq.mpr (cycleType_pow_coprime g k hk).symm

noncomputable def F {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)) : ℂ :=
  ∑ k ∈ Finset.range (orderOf g), V.character (g ^ k)

theorem F_conj {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n))) (g x : Equiv.Perm (Fin n)) :
    F V (x * g * x⁻¹) = F V g := by
  unfold F
  have : orderOf (x * g * x⁻¹) = orderOf g := by
    simpa using orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective g
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conj_pow, FDRep.char_conj]

theorem cyclicFixedDim_eq {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)) :
    (OMA.S_mo_341846.cyclicFixedDim V g : ℂ) = (orderOf g : ℂ)⁻¹ * F V g := by
  let H := Subgroup.zpowers g
  letI : Fintype H := Fintype.ofFinite _
  have hc : (Nat.card H : ℂ) ≠ 0 := by
    have := Nat.card_pos (α := H); exact_mod_cast this.ne'
  letI : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hc
  have := Representation.card_inv_mul_sum_char_eq_finrank (V.ρ.comp H.subtype)
  unfold OMA.S_mo_341846.cyclicFixedDim
  rw [← this, Nat.card_zpowers]
  congr 1
  unfold F
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  rw [← Fintype.sum_equiv (finEquivZPowers hfin) (fun i => V.character (g ^ (i : ℕ))) _
    (fun i => rfl), Fin.sum_univ_eq_sum_range (fun k => V.character (g ^ k))]

theorem F_eq {n : ℕ} (c : ConjClasses (Equiv.Perm (Fin n)) → Equiv.Perm (Fin n))
    (hc : ∀ C, ConjClasses.mk (c C) = C) (V W : FDRep ℂ (Equiv.Perm (Fin n)))
    (h : ∀ C, OMA.S_mo_341846.cyclicFixedDim V (c C) = OMA.S_mo_341846.cyclicFixedDim W (c C))
    (g : Equiv.Perm (Fin n)) : F V g = F W g := by
  have hcj : IsConj g (c (ConjClasses.mk g)) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (hc (ConjClasses.mk g)).symm
  obtain ⟨x, hx⟩ := isConj_iff.mp hcj
  have e := h (ConjClasses.mk g)
  have e' : (OMA.S_mo_341846.cyclicFixedDim V (c (ConjClasses.mk g)) : ℂ) =
      OMA.S_mo_341846.cyclicFixedDim W (c (ConjClasses.mk g)) := by rw [e]
  rw [cyclicFixedDim_eq, cyclicFixedDim_eq, ← hx, F_conj, F_conj] at e'
  have h0 : (orderOf (x * g * x⁻¹) : ℂ)⁻¹ ≠ 0 := by
    have := orderOf_pos (x * g * x⁻¹); simp only [ne_eq, inv_eq_zero, Nat.cast_eq_zero]; omega
  exact mul_left_cancel₀ h0 e'

theorem char_eq {n : ℕ} (V W : FDRep ℂ (Equiv.Perm (Fin n)))
    (hF : ∀ g, F V g = F W g) : ∀ g, V.character g = W.character g := by
  suffices H : ∀ m, ∀ g : Equiv.Perm (Fin n), orderOf g = m → V.character g = W.character g from
    fun g => H _ g rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro g hg
  have hm : 0 < m := hg ▸ orderOf_pos g
  have key := hF g
  unfold F at key
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at key
  have hterm : ∀ k ∈ Finset.range (orderOf g),
      V.character (g ^ k) - W.character (g ^ k) =
        if orderOf (g ^ k) = orderOf g then V.character g - W.character g else 0 := by
    intro k _
    split_ifs with hk
    · have hcop : Nat.Coprime k (orderOf g) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp at hk; rw [← hk]; simp
        · rw [orderOf_pow' g hk0.ne'] at hk
          have hpos := orderOf_pos g
          have hd : Nat.gcd (orderOf g) k ≠ 0 := Nat.gcd_ne_zero_left hpos.ne'
          have : Nat.gcd (orderOf g) k = 1 := by
            have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf g) k)
            rw [hk] at h3
            exact (Nat.mul_eq_left hpos.ne').mp h3
          rw [Nat.Coprime, Nat.gcd_comm]; exact this
      obtain ⟨x, hx⟩ := isConj_iff.mp (isConj_pow g k hcop)
      rw [← hx, FDRep.char_conj, FDRep.char_conj]
    · have hdvd := orderOf_pow_dvd (x := g) k
      have hlt : orderOf (g ^ k) < m := by
        rw [← hg]; exact lt_of_le_of_ne (Nat.le_of_dvd (orderOf_pos g) hdvd) hk
      rw [ih _ hlt _ rfl, sub_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul] at key
  have hne : (Finset.filter (fun k => orderOf (g ^ k) = orderOf g)
      (Finset.range (orderOf g))).card ≠ 0 := by
    rw [Finset.card_ne_zero]
    refine ⟨1 % orderOf g, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range, pow_mod_orderOf, pow_one]
    exact ⟨Nat.mod_lt _ (orderOf_pos g), rfl⟩
  have := (mul_eq_zero.mp key).resolve_left (by exact_mod_cast hne)
  exact sub_eq_zero.mp this

end OMA.P341846

theorem OMA.solution : type_of% @OMA.S_mo_341846.main := by
  intro n c hc V W _ hdim T _
  have hch := OMA.P341846.char_eq V W (OMA.P341846.F_eq c hc V W hdim)
  have hV := FDRep.scalar_product_char_eq_finrank_equivariant T V
  have hW := FDRep.scalar_product_char_eq_finrank_equivariant T W
  simp_rw [hch] at hV
  exact_mod_cast hV.symm.trans hW
