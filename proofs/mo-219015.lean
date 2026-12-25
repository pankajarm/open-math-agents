import OMAStatements.S_mo_219015
import Mathlib

open WittVector

namespace OMA_H_S

lemma grow (K v : ℕ) : K * v ≤ 2 ^ v + K * K := by
  rcases le_or_gt v K with h | h
  · exact le_add_of_le_right (Nat.mul_le_mul_left _ h)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have h1 : K * t ≤ 2 ^ K * 2 ^ t := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    rw [pow_add, Nat.mul_add]; omega

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_219015.main := by
  intro p _ k _ _ _
  open OMA.S_mo_219015 in
  have hp : p.Prime := Fact.out
  have hp0 : (p : WittVector p k) ≠ 0 := WittVector.p_nonzero p k
  have hirr := WittVector.irreducible (p := p) (k := k)
  refine ⟨?_, ?_⟩
  · classical
    let F : ℕ → ℤ → WittVector p k := fun m n =>
      if h : ∃ j, n = (p : ℤ) ^ (2 * Nat.pair m j) then (p : WittVector p k) ^ (Nat.pair m h.choose) else 0
    have inj : ∀ a b : ℕ, (p : ℤ) ^ (2 * a) = (p : ℤ) ^ (2 * b) → a = b := by
      intro a b h
      have : p ^ (2 * a) = p ^ (2 * b) := by exact_mod_cast h
      have := Nat.pow_right_injective hp.two_le this
      omega
    have Fval : ∀ m m' j, F m ((p : ℤ) ^ (2 * Nat.pair m' j))
        = if m = m' then (p : WittVector p k) ^ (Nat.pair m' j) else 0 := by
      intro m m' j
      simp only [F]
      split_ifs with h h' h'
      · have := inj _ _ h.choose_spec
        rw [Nat.pair_eq_pair] at this
        exact congrArg (fun a => (p : WittVector p k) ^ a) (inj _ _ h.choose_spec).symm
      · have := inj _ _ h.choose_spec
        rw [Nat.pair_eq_pair] at this
        exact absurd this.1.symm h'
      · exact absurd ⟨j, by rw [h']⟩ h
      · rfl
    have mem : ∀ m, F m ∈ OMA.S_mo_219015.Conv p k := by
      intro m N
      refine ((Set.finite_Iio N).image (fun a => (p : ℤ) ^ (2 * a))).subset fun n hn => ?_
      simp only [Set.mem_setOf_eq, F] at hn
      split_ifs at hn with h
      · refine ⟨Nat.pair m h.choose, ?_, h.choose_spec.symm⟩
        by_contra hc
        exact hn (pow_dvd_pow _ (not_lt.1 hc))
      · exact absurd (dvd_zero _) hn
    refine ⟨fun m => Submodule.Quotient.mk ⟨F m, mem m⟩, ?_⟩
    rw [linearIndependent_iff']
    intro s g hg m hm
    have h1 : (∑ i ∈ s, g i • (⟨F i, mem i⟩ : OMA.S_mo_219015.Conv p k)) ∈
        ((OMA.S_mo_219015.Conv p k).map (OMA.S_mo_219015.theta p k)).comap
          (OMA.S_mo_219015.Conv p k).subtype := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      refine Eq.trans ?_ hg
      exact Finset.sum_congr rfl fun _ _ => rfl
    obtain ⟨d, hd, hde⟩ := h1
    have key : ∀ j, g m = (p : WittVector p k) ^ (Nat.pair m j) * d ((p : ℤ) ^ (2 * Nat.pair m j)) := by
      intro j
      have := congrFun hde ((p : ℤ) ^ (2 * Nat.pair m j))
      simp only [Submodule.coe_subtype, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fval, mul_ite, mul_zero] at this
      rw [Finset.sum_ite_eq' s m, if_pos hm] at this
      change (((p : ℤ) ^ (2 * Nat.pair m j) : ℤ) : WittVector p k) * d _ = _ at this
      push_cast at this
      rw [show (p : WittVector p k) ^ (2 * Nat.pair m j) = (p : WittVector p k) ^ (Nat.pair m j) * (p : WittVector p k) ^ (Nat.pair m j) by
        rw [two_mul, pow_add], mul_assoc, mul_comm (g m)] at this
      exact (mul_left_cancel₀ (pow_ne_zero _ hp0) this).symm
    by_contra hne
    obtain ⟨N, hN⟩ := FiniteMultiplicity.of_not_isUnit hirr.not_isUnit hne
    apply hN
    have inf : (Set.range fun j => (p : ℤ) ^ (2 * Nat.pair m j)).Infinite := by
      refine Set.infinite_range_of_injective fun a b h => ?_
      exact (Nat.pair_eq_pair.1 (inj _ _ h)).2
    obtain ⟨n, ⟨j, rfl⟩, hj⟩ := inf.exists_notMem_finset (hd (N + 1)).toFinset
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hj
    rw [key j]
    exact Dvd.dvd.mul_left hj _
  · intro S hS
    let E : (ℤ → WittVector p k) → (ℤ → WittVector p k) := fun c n =>
      if (p : ℤ) ∣ n then frobenius (c (n / p)) else 0
    have frobdvd : ∀ (N : ℕ) (x : WittVector p k), (p : WittVector p k) ^ N ∣ x →
        (p : WittVector p k) ^ N ∣ frobenius x := by
      intro N x h
      have := map_dvd (frobenius : WittVector p k →+* WittVector p k) h
      rwa [map_pow, map_natCast] at this
    have Emem : ∀ c ∈ S, E c ∈ S := by
      intro c hc
      rcases hS with rfl | rfl
      · intro N
        refine ((hc N).image (fun q => (p : ℤ) * q)).subset fun n hn => ?_
        simp only [Set.mem_setOf_eq, E] at hn
        split_ifs at hn with h
        · exact ⟨n / p, fun h' => hn (frobdvd _ _ h'), Int.mul_ediv_cancel' h⟩
        · exact absurd (dvd_zero _) hn
      · obtain ⟨A, C, h⟩ := hc
        refine ⟨p * A, p * C, fun N n hn => ?_⟩
        simp only [E]
        split_ifs with hd
        · refine frobdvd _ _ (h N _ ?_)
          obtain ⟨q, rfl⟩ := hd
          rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
          rw [Int.natAbs_mul, Int.natAbs_natCast, mul_assoc, ← mul_add] at hn
          exact Nat.le_of_mul_le_mul_left hn hp.pos
        · exact dvd_zero _
    have FE : ∀ c, OMA.S_mo_219015.Frob p k c = (p : WittVector p k) • E c := by
      intro c; funext n
      change (if (p : ℤ) ∣ n then (p : WittVector p k) * frobenius (c (n / p)) else 0) = _
      simp only [Pi.smul_apply, smul_eq_mul, E, mul_ite, mul_zero]
    have Fmem : ∀ c ∈ S, OMA.S_mo_219015.Frob p k c ∈ S := by
      intro c hc; rw [FE]; exact S.smul_mem _ (Emem c hc)
    let res : OMA.S_mo_219015.H1 p k S →ₗ[WittVector p k] WittVector p k :=
      Submodule.liftQ _ ((LinearMap.proj (0 : ℤ)).comp S.subtype) (by
        rintro x ⟨d, _, hde⟩
        have := congrFun hde 0
        change ((0 : ℤ) : WittVector p k) * d 0 = x.1 0 at this
        simpa using this.symm)
    let G : S →ₛₗ[(frobenius : WittVector p k →+* WittVector p k)] S :=
      LinearMap.codRestrict S ((OMA.S_mo_219015.Frob p k).comp S.subtype) (fun c => Fmem _ c.2)
    have hG : (((S.map (OMA.S_mo_219015.theta p k)).comap S.subtype)) ≤
        (((S.map (OMA.S_mo_219015.theta p k)).comap S.subtype)).comap G := by
      rintro x ⟨d, hd, hde⟩
      refine ⟨E d, Emem d hd, ?_⟩
      funext n
      change (n : WittVector p k) * E d n = OMA.S_mo_219015.Frob p k x.1 n
      change _ = (if (p : ℤ) ∣ n then (p : WittVector p k) * frobenius (x.1 (n / p)) else 0)
      simp only [E]
      split_ifs with h
      · have e : x.1 (n / p) = ((n / p : ℤ) : WittVector p k) * d (n / p) := (congrFun hde (n / p)).symm
        obtain ⟨q, rfl⟩ := h
        rw [e, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero), map_mul, map_intCast]
        push_cast; ring
      · simp
    refine ⟨res, Submodule.mapQ _ _ G hG, fun c => rfl, ?_, ?_, ?_, ?_⟩
    · intro c c' h
      rw [Submodule.mapQ_apply]
      congr 1
      exact Subtype.ext h.symm
    · intro x
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change (if (p : ℤ) ∣ 0 then (p : WittVector p k) * frobenius (c.1 (0 / p)) else 0) = p * frobenius (c.1 0)
      simp
    · intro x
      have mem : (Pi.single 0 x : ℤ → WittVector p k) ∈ S := by
        rcases hS with rfl | rfl
        · intro N
          refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
          by_contra h
          exact hn (by rw [Pi.single_eq_of_ne (by simpa using h)]; exact dvd_zero _)
        · refine ⟨0, 1, fun N n hn => ?_⟩
          rw [Pi.single_eq_of_ne (by omega)]; exact dvd_zero _
      refine ⟨Submodule.Quotient.mk ⟨_, mem⟩, ?_⟩
      change (Pi.single 0 x : ℤ → WittVector p k) 0 = x
      simp
    · intro hO y hy
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change c.1 0 = 0 at hy
      have hc : c.1 ∈ OMA.S_mo_219015.Over p k := hO ▸ c.2
      obtain ⟨A0, C, h⟩ := hc
      obtain ⟨A, hA, h⟩ : ∃ A, 1 ≤ A ∧ ∀ (N : ℕ) (n : ℤ), A * N + C ≤ n.natAbs →
          (p : WittVector p k) ^ N ∣ c.1 n := by
        refine ⟨A0 + 1, by omega, fun N n hn => h N n ?_⟩
        nlinarith
      have val : ∀ n : ℤ, n ≠ 0 → ∃ (v : ℕ) (u : WittVector p k), IsUnit u ∧
          (n : WittVector p k) = (p : WittVector p k) ^ v * u ∧ 2 * A * v ≤ n.natAbs + 2 * A * (2 * A) := by
        intro n hn
        obtain ⟨u, hu, hnd⟩ := (Int.finiteMultiplicity_iff.2
          ⟨show (p : ℤ).natAbs ≠ 1 by simpa using hp.ne_one, hn⟩).exists_eq_pow_mul_and_not_dvd
        generalize multiplicity (p : ℤ) n = v at hu
        refine ⟨v, (u : WittVector p k), ?_, ?_, ?_⟩
        · apply WittVector.isUnit_of_coeff_zero_ne_zero
          change WittVector.constantCoeff (u : WittVector p k) ≠ 0
          rw [map_intCast, Ne, CharP.intCast_eq_zero_iff k p]
          exact hnd
        · rw [hu]; push_cast; ring
        · have hu0 : u ≠ 0 := by rintro rfl; exact hn (by simpa using hu)
          have h1 : p ^ v ≤ n.natAbs := by
            rw [hu, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
            exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hu0)
          have h2 : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp.two_le _
          have h3 := OMA_H_S.grow (2 * A) v
          omega
      let m := 4 * A + 2 * C
      have ex : ∀ n : ℤ, ∃ d : WittVector p k, (n : WittVector p k) * d = (p : WittVector p k) ^ m * c.1 n ∧
          ∀ N, 2 * A * N + (2 * C + 2 * A * (2 * A)) ≤ n.natAbs → (p : WittVector p k) ^ N ∣ d := by
        intro n
        by_cases hn : n = 0
        · exact ⟨0, by simp [hn, hy], fun N _ => dvd_zero _⟩
        obtain ⟨v, u, hu, e, hv⟩ := val n hn
        have h1 : (p : WittVector p k) ^ v ∣ (p : WittVector p k) ^ m * c.1 n := by
          rcases le_or_gt v m with hvm | hvm
          · exact Dvd.dvd.mul_right (pow_dvd_pow _ hvm) _
          · refine Dvd.dvd.mul_left (h v n ?_) _
            have : A * (4 * A + 2 * C) ≤ A * v := Nat.mul_le_mul_left _ hvm.le
            have : 2 * C ≤ A * (2 * C) := Nat.le_mul_of_pos_left _ hA
            nlinarith
        obtain ⟨t, ht⟩ := h1
        obtain ⟨w, hw⟩ := hu.exists_right_inv
        refine ⟨w * t, ?_, fun N hN => ?_⟩
        · rw [e, ht]
          linear_combination ((p : WittVector p k) ^ v * t) * hw
        · refine Dvd.dvd.mul_left ?_ _
          have h2 : (p : WittVector p k) ^ (N + v) ∣ c.1 n := h _ _ (by nlinarith)
          have h3 : (p : WittVector p k) ^ v * (p : WittVector p k) ^ N ∣ (p : WittVector p k) ^ v * t := by
            rw [← ht, ← pow_add, add_comm]
            exact Dvd.dvd.mul_left h2 _
          exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).1 h3
      choose d hd1 hd2 using ex
      refine ⟨m, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨d, ?_, funext hd1⟩
      rw [hO]
      exact ⟨2 * A, 2 * C + 2 * A * (2 * A), fun N n hn => hd2 n N hn⟩
