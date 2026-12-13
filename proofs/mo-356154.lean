import OMAStatements.S_mo_356154
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators

namespace OMA.X213c

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The summation map from the product of primary components. -/
noncomputable def sumMap (G : Type) [AddCommGroup G] [Fintype G] :
    (∀ p : (Fintype.card G).primeFactors, AddCommGroup.primaryComponent G p.1) →+ G :=
  ∑ i : (Fintype.card G).primeFactors,
    (AddCommGroup.primaryComponent G i.1).subtype.comp (Pi.evalAddMonoidHom _ i)

theorem sumMap_apply (x : ∀ p : (Fintype.card G).primeFactors,
    AddCommGroup.primaryComponent G p.1) : sumMap G x = ∑ i, (x i : G) := by
  simp [sumMap]

theorem order_of_mem {r : ℕ} (hr : r.Prime) {x : G}
    (hx : x ∈ AddCommGroup.primaryComponent G r) :
    ∃ l, addOrderOf x = r ^ l ∧ r ^ l ∣ r ^ ((Fintype.card G).factorization r) := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow hr).1 (addOrderOf_dvd_of_nsmul_eq_zero hk)
  refine ⟨l, hl, ?_⟩
  have hd : r ^ l ∣ Fintype.card G := hl ▸ addOrderOf_dvd_card
  exact pow_dvd_pow _ ((hr.pow_dvd_iff_le_factorization Fintype.card_ne_zero).1 hd)

theorem inj : Function.Injective (sumMap G) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [sumMap_apply] at hx
  funext i
  have hp : i.1.Prime := Nat.prime_of_mem_primeFactors i.2
  set m := ∏ j ∈ (Fintype.card G).primeFactors.erase i.1, j ^ ((Fintype.card G).factorization j) with hm
  have hkill : ∀ j : (Fintype.card G).primeFactors, j ≠ i → m • (x j : G) = 0 := by
    intro j hj
    obtain ⟨l, hl, hdvd⟩ := order_of_mem (Nat.prime_of_mem_primeFactors j.2) (x j).2
    apply addOrderOf_dvd_iff_nsmul_eq_zero.1
    rw [hl]
    refine hdvd.trans (Finset.dvd_prod_of_mem _ ?_)
    exact Finset.mem_erase.2 ⟨fun h => hj (Subtype.ext h), j.2⟩
  have hcop : Nat.Coprime i.1 m := by
    rw [hm]
    apply Nat.Coprime.prod_right
    intro j hj
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hj))).2
      (Finset.ne_of_mem_erase hj).symm
  have h1 : m • (x i : G) = 0 := by
    have := congrArg (fun y => m • y) hx
    simp only [smul_zero, Finset.smul_sum] at this
    rwa [Finset.sum_eq_single i (fun j _ hj => hkill j hj) (by simp)] at this
  obtain ⟨l, hl, -⟩ := order_of_mem hp (x i).2
  have hd : addOrderOf (x i : G) ∣ m := addOrderOf_dvd_of_nsmul_eq_zero h1
  rw [hl] at hd
  have : i.1 ^ l = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_left l hcop) hd
  have h0 : addOrderOf (x i : G) = 1 := hl.trans this
  rw [AddMonoid.addOrderOf_eq_one_iff] at h0
  exact Subtype.ext h0

theorem single_mem {p : ℕ} (hp : p ∈ (Fintype.card G).primeFactors) {g : G}
    (hg : g ∈ AddCommGroup.primaryComponent G p) : g ∈ (sumMap G).range := by
  classical
  refine ⟨Pi.single (⟨p, hp⟩ : (Fintype.card G).primeFactors) ⟨g, hg⟩, ?_⟩
  rw [sumMap_apply, Finset.sum_eq_single (⟨p, hp⟩ : (Fintype.card G).primeFactors)]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem surj_aux (o : ℕ) : ∀ g : G, addOrderOf g = o → g ∈ (sumMap G).range := by
  induction o using Nat.strong_induction_on with
  | _ o ih =>
  intro g hg
  have ho : 0 < o := hg ▸ addOrderOf_pos g
  rcases Nat.lt_or_ge o 2 with h | h
  · have : o = 1 := by omega
    rw [this, AddMonoid.addOrderOf_eq_one_iff] at hg
    rw [hg]; exact zero_mem _
  have hp : (o.minFac).Prime := Nat.minFac_prime (by omega)
  set p := o.minFac
  set a := p ^ (o.factorization p)
  set b := o / a
  have hab : a * b = o := Nat.ordProj_mul_ordCompl_eq_self o p
  have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hp (by omega)).pow_left _
  have hpo : p ∣ o := Nat.minFac_dvd o
  have hpn : p ∈ (Fintype.card G).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, hpo.trans (hg ▸ addOrderOf_dvd_card), Fintype.card_ne_zero⟩
  have ha1 : 1 < a := by
    apply Nat.one_lt_pow
    · exact (Nat.Prime.factorization_pos_of_dvd hp (by omega) hpo).ne'
    · exact hp.one_lt
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hab; omega
    · exact h0
  rcases Nat.lt_or_ge b 2 with hb | hb
  · have hb1 : b = 1 := by omega
    apply single_mem hpn
    refine ⟨o.factorization p, ?_⟩
    have : a = o := by rw [← hab, hb1, mul_one]
    show a • g = 0
    rw [this, ← hg]; exact addOrderOf_nsmul_eq_zero g
  · have hA : a • g ∈ (sumMap G).range := by
      have hd : addOrderOf (a • g) ∣ b := by
        apply addOrderOf_dvd_of_nsmul_eq_zero
        rw [← mul_nsmul', mul_comm, hab, ← hg, addOrderOf_nsmul_eq_zero]
      have := Nat.le_of_dvd hb0 hd
      exact ih _ (by nlinarith) _ rfl
    have hB : b • g ∈ (sumMap G).range := by
      have hd : addOrderOf (b • g) ∣ a := by
        apply addOrderOf_dvd_of_nsmul_eq_zero
        rw [← mul_nsmul', hab, ← hg, addOrderOf_nsmul_eq_zero]
      have := Nat.le_of_dvd (by omega) hd
      exact ih _ (by nlinarith) _ rfl
    have hbez : (1 : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by
      have := Nat.gcd_eq_gcd_ab a b
      rw [hcop] at this
      exact_mod_cast this
    have : g = Nat.gcdA a b • (a • g) + Nat.gcdB a b • (b • g) := by
      conv_lhs => rw [← one_smul ℤ g, hbez]
      rw [add_smul, mul_comm (a : ℤ), mul_comm (b : ℤ), mul_smul, mul_smul, natCast_zsmul,
        natCast_zsmul]
    rw [this]
    exact add_mem (AddSubgroup.zsmul_mem _ hA _) (AddSubgroup.zsmul_mem _ hB _)

theorem surj : Function.Surjective (sumMap G) := fun g => surj_aux _ g rfl

end OMA.X213c

theorem OMA.solution : type_of% @OMA.S_mo_356154.main := by
  intro G _ _
  have e := AddEquiv.ofBijective (OMA.X213c.sumMap G) ⟨OMA.X213c.inj, OMA.X213c.surj⟩
  refine ⟨⟨e.symm⟩, ?_⟩
  have h : Nat.card G = ∏ p ∈ (Fintype.card G).primeFactors,
      Nat.card (AddCommGroup.primaryComponent G p) := by
    rw [Nat.card_congr e.symm.toEquiv, Nat.card_pi]
    exact Finset.prod_coe_sort _ (fun p => Nat.card (AddCommGroup.primaryComponent G p))
  exact Nat.card_eq_fintype_card.symm.trans h
