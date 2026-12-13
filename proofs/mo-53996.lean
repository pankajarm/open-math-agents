import OMAStatements.S_mo_53996
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212W1SQ

theorem part2 : ∀ (N d : ℕ), 1 ≤ N → 1 ≤ d →
      (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ d) → IsSquare (p ^ (N.factorization p))) →
      ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧ k ∣ 2 * d ∧ N = k * m ^ 2 := by
  intro N d hN hd h
  obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  refine ⟨a, b, ha, hb, ?_, by rw [← hab]; ring⟩
  have h2d : 2 * d ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd ha.ne' h2d]
  intro q
  by_cases hq : q.Prime
  · by_cases hqa : q ∣ a
    · have h1 := (Nat.squarefree_iff_factorization_le_one ha.ne').mp hsq q
      have h1' : 1 ≤ a.factorization q := (hq.dvd_iff_one_le_factorization ha.ne').mp hqa
      have hdv : q ∣ 2 * d := by
        by_contra hnd
        have hq2 : q ≠ 2 := by rintro rfl; exact hnd (dvd_mul_right 2 d)
        have hqd : ¬ q ∣ d := fun hh => hnd (dvd_mul_of_dvd_right hh 2)
        obtain ⟨c, hc⟩ := h q hq hq2 hqd
        have hc0 : c ≠ 0 := by
          rintro rfl; simp at hc; exact hq.ne_zero hc.1
        have e1 := congrArg (fun m => m.factorization q) hc
        simp only [hq.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_mul hc0 hc0, Finsupp.add_apply] at e1
        rw [← hab, Nat.factorization_mul (by positivity) ha.ne', Nat.factorization_pow,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at e1
        omega
      have := (hq.dvd_iff_one_le_factorization h2d).mp hdv
      omega
    · have : a.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqa
      rw [this]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; exact Nat.zero_le _

theorem cyc_mem {N : ℕ} [NeZero N] {n : ℕ} (z w : ZMod N) (hz : addOrderOf z = n)
    (hw : n • w = 0) : w ∈ AddSubgroup.zmultiples z := by
  classical
  have hn : 0 < n := hz ▸ addOrderOf_pos z
  let F : Finset (ZMod N) := Finset.univ.filter (fun a => n • a = 0)
  have hF : F.card ≤ n := IsAddCyclic.card_nsmul_eq_zero_le hn
  let Z : Finset (ZMod N) := (AddSubgroup.zmultiples z : Set (ZMod N)).toFinset
  have hZ : Z.card = n := by
    rw [← hz, ← Nat.card_zmultiples z]
    show Z.card = Nat.card (↑(AddSubgroup.zmultiples z : Set (ZMod N)))
    rw [Nat.card_eq_card_toFinset]
  have hZF : Z ⊆ F := by
    intro a ha
    simp only [Z, Set.mem_toFinset, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff] at ha
    obtain ⟨k, rfl⟩ := ha
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [smul_comm, ← hz, addOrderOf_nsmul_eq_zero, smul_zero]
  have heq : Z = F := Finset.eq_of_subset_of_card_le hZF (by rw [hZ]; exact hF)
  have : w ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  rw [← heq] at this
  simpa [Z] using this

theorem B_nsmul_left {H : Type*} [AddCommGroup H] {N : ℕ} (B : H →+ H →+ ZMod N) (k : ℕ)
    (a b : H) : B (k • a) b = k • B a b := by
  rw [map_nsmul]; rfl

theorem B_zsmul_left {H : Type*} [AddCommGroup H] {N : ℕ} (B : H →+ H →+ ZMod N) (k : ℤ)
    (a b : H) : B (k • a) b = k • B a b := by
  rw [map_zsmul]; rfl

theorem sq_aux (m : ℕ) : ∀ (H : Type*) [AddCommGroup H] [Fintype H] (N : ℕ) [NeZero N],
    Fintype.card H = m →
    (∀ x : H, N • x = 0) →
    ∀ (B : H →+ H →+ ZMod N),
      (∀ x : H, B x x = 0) →
      (∀ x : H, (∀ y : H, B x y = 0) → x = 0) →
      IsSquare (Fintype.card H) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro H _ _ N _ hm hN B halt hnd
  classical
  have skew : ∀ a b : H, B b a = -B a b := by
    intro a b
    have := halt (a + b)
    simp only [map_add, AddMonoidHom.add_apply, halt] at this
    rw [eq_neg_iff_add_eq_zero]
    rw [zero_add, add_zero] at this
    exact this
  by_cases htriv : ∀ x : H, x = 0
  · have : Fintype.card H = 1 := by
      rw [Fintype.card_eq_one_iff]; exact ⟨0, htriv⟩
    rw [this]; exact ⟨1, rfl⟩
  push Not at htriv
  obtain ⟨x0, hx0⟩ := htriv
  have hEx : AddMonoid.ExponentExists H := AddMonoid.ExponentExists.of_finite
  obtain ⟨x, hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent hEx
  set n := addOrderOf x with hn
  have hkill : ∀ g : H, n • g = 0 := by
    intro g; rw [hx]; exact AddMonoid.exponent_nsmul_eq_zero g
  have hn1 : 1 < n := by
    have hpos : 0 < n := addOrderOf_pos x
    by_contra hc
    have : n = 1 := by omega
    apply hx0
    have := hkill x0
    rwa [‹n = 1›, one_nsmul] at this
  -- find y with addOrderOf (B x y) = n
  obtain ⟨y, hy⟩ : ∃ y : H, addOrderOf (B x y) = n := by
    let R := (B x).range
    obtain ⟨r, hr⟩ := AddMonoid.exists_addOrderOf_eq_exponent
      (AddMonoid.ExponentExists.of_finite (G := R))
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.mp r.2
    refine ⟨y, ?_⟩
    have hor : addOrderOf (B x y) = addOrderOf r := by
      rw [← AddSubgroup.addOrderOf_coe, hy]
    rw [hor]
    apply Nat.dvd_antisymm
    · apply addOrderOf_dvd_of_nsmul_eq_zero
      apply Subtype.ext
      rw [AddSubgroup.coe_nsmul, ← hy, ← B_nsmul_left, hkill]
      simp
    · apply addOrderOf_dvd_of_nsmul_eq_zero
      apply hnd
      intro h
      rw [B_nsmul_left]
      have := AddMonoid.exponent_nsmul_eq_zero (⟨B x h, AddMonoidHom.mem_range.mpr ⟨h, rfl⟩⟩ : R)
      rw [← hr] at this
      exact congrArg Subtype.val this
  set z := B x y with hz
  set w := B y x with hw
  have hwz : w = -z := skew x y
  have hwo : addOrderOf w = n := by rw [hwz, addOrderOf_neg, hy]
  let Ψ : H →+ ZMod N × ZMod N := (B x).prod (B y)
  let K := Ψ.ker
  have memK : ∀ k : H, k ∈ K ↔ B x k = 0 ∧ B y k = 0 := by
    intro k
    simp [K, Ψ, AddMonoidHom.mem_ker, Prod.ext_iff]
  have Bxx := halt x
  have Byy := halt y
  have tors : ∀ a h : H, n • B a h = 0 := by
    intro a h; rw [← B_nsmul_left, hkill, map_zero, AddMonoidHom.zero_apply]
  have decomp : ∀ h : H, ∃ α β : ℤ, h - β • y - α • x ∈ K := by
    intro h
    obtain ⟨β, hβ⟩ := AddSubgroup.mem_zmultiples_iff.mp (cyc_mem z (B x h) hy (tors x h))
    obtain ⟨α, hα⟩ := AddSubgroup.mem_zmultiples_iff.mp (cyc_mem w (B y h) hwo (tors y h))
    refine ⟨α, β, (memK _).mpr ⟨?_, ?_⟩⟩
    · rw [map_sub, map_sub, map_zsmul, map_zsmul, Bxx, smul_zero, sub_zero, ← hβ, sub_self]
    · rw [map_sub, map_sub, map_zsmul, map_zsmul, Byy, smul_zero, sub_zero, ← hα, sub_self]
  have Kperp : ∀ k ∈ K, (∀ k' ∈ K, B k k' = 0) → ∀ h : H, B k h = 0 := by
    intro k hk hk' h
    obtain ⟨α, β, hm⟩ := decomp h
    have e := hk' _ hm
    have hk2 := (memK k).mp hk
    have h1 : B k y = 0 := by rw [skew, hk2.2, neg_zero]
    have h2 : B k x = 0 := by rw [skew, hk2.1, neg_zero]
    rw [map_sub, map_sub, map_zsmul, map_zsmul, h1, h2, smul_zero, smul_zero, sub_zero,
      sub_zero] at e
    exact e
  let B' : K →+ K →+ ZMod N :=
    AddMonoidHom.mk' (fun k => (B k).comp K.subtype) (by
      intro a b; ext c; simp)
  have hB' : ∀ a b : K, B' a b = B a b := fun _ _ => rfl
  -- cardinality
  have hcard : Nat.card H = Nat.card K * Nat.card Ψ.range := by
    have := AddSubgroup.card_mul_index K
    rw [show K.index = Nat.card Ψ.range from AddSubgroup.index_ker Ψ] at this
    exact this.symm
  have hrange : Nat.card Ψ.range = n * n := by
    apply le_antisymm
    · let F : Finset (ZMod N) := Finset.univ.filter (fun a => n • a = 0)
      have hF : F.card ≤ n := IsAddCyclic.card_nsmul_eq_zero_le (by omega)
      have hsub : (Ψ.range : Set (ZMod N × ZMod N)).toFinset ⊆ F ×ˢ F := by
        intro q hq
        simp only [Set.mem_toFinset, SetLike.mem_coe, AddMonoidHom.mem_range] at hq
        obtain ⟨g, rfl⟩ := hq
        simp only [Finset.mem_product, F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨tors x g, tors y g⟩
      calc Nat.card Ψ.range = (Ψ.range : Set (ZMod N × ZMod N)).toFinset.card :=
            Nat.card_eq_card_toFinset _
        _ ≤ (F ×ˢ F).card := Finset.card_le_card hsub
        _ = F.card * F.card := Finset.card_product _ _
        _ ≤ n * n := Nat.mul_le_mul hF hF
    · let f : Fin n × Fin n → Ψ.range := fun ab =>
        ⟨Ψ ((ab.1 : ℕ) • x + (ab.2 : ℕ) • y), AddMonoidHom.mem_range.mpr ⟨_, rfl⟩⟩
      have hfv : ∀ ab : Fin n × Fin n, (f ab : ZMod N × ZMod N) =
          ((ab.2 : ℕ) • z, (ab.1 : ℕ) • w) := by
        intro ab
        simp only [f, Ψ, AddMonoidHom.prod_apply, map_add, map_nsmul, Bxx, Byy]
        rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_zero, zero_add, add_zero]
      have hf : Function.Injective f := by
        intro ab cd he
        have he' := congrArg Subtype.val he
        rw [hfv, hfv, Prod.mk.injEq] at he'
        have i2 := nsmul_injOn_Iio_addOrderOf (x := z)
          (show (ab.2 : ℕ) ∈ Set.Iio (addOrderOf z) by rw [hy]; exact ab.2.2)
          (show (cd.2 : ℕ) ∈ Set.Iio (addOrderOf z) by rw [hy]; exact cd.2.2) he'.1
        have i1 := nsmul_injOn_Iio_addOrderOf (x := w)
          (show (ab.1 : ℕ) ∈ Set.Iio (addOrderOf w) by rw [hwo]; exact ab.1.2)
          (show (cd.1 : ℕ) ∈ Set.Iio (addOrderOf w) by rw [hwo]; exact cd.1.2) he'.2
        exact Prod.ext (Fin.ext i1) (Fin.ext i2)
      have := Nat.card_le_card_of_injective f hf
      simpa using this
  have hKlt : Fintype.card K < m := by
    rw [← hm, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hrange]
    have : 0 < Nat.card K := Nat.card_pos
    have : 2 * 2 ≤ n * n := Nat.mul_le_mul hn1 hn1
    nlinarith
  obtain ⟨c, hc⟩ := ih (Fintype.card K) hKlt K N rfl
    (fun k => Subtype.ext (by simp [hN]))
    B' (fun k => halt k)
    (fun k hk => Subtype.ext (by
      apply hnd
      exact Kperp k k.2 (fun k' hk'2 => hk ⟨k', hk'2⟩)))
  refine ⟨c * n, ?_⟩
  rw [← Nat.card_eq_fintype_card, hcard, hrange, Nat.card_eq_fintype_card, hc]
  ring

end OMA.X212W1SQ

theorem OMA.solution : type_of% @OMA.S_mo_53996.main :=
  ⟨fun H _ _ N _ hN B halt hnd => OMA.X212W1SQ.sq_aux _ H N rfl hN B halt hnd,
    OMA.X212W1SQ.part2⟩
