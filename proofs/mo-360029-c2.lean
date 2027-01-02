import OMAStatements.S_mo_360029_c2
import Mathlib

namespace OMA.W0J_mo_360029

theorem key (p : ℕ) (F : Type) [Field F] [Fintype F] (hp : p.Prime) (hcard : Fintype.card F = p ^ 2)
    (χ : MulChar F ℂ) (hχ : ∀ n : ℕ, (n : F) ≠ 0 → χ (n : F) = 1) (h2 : χ * χ ≠ 1) :
    (∑ a : F, χ a * χ (1 - a)) = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : ((p : ℕ) : F) = 0 := by
    have h := FiniteField.cast_card_eq_zero F
    rw [hcard, Nat.cast_pow] at h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  have hχ1 : χ ≠ 1 := by
    intro h; apply h2; rw [h, one_mul]
  let i : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hi : Function.Injective i := ZMod.castHom_injective F
  have hχi : ∀ c : ZMod p, c ≠ 0 → χ (i c) = 1 := by
    intro c hc
    have : i c = ((c.val : ℕ) : F) := by
      rw [← map_natCast i, ZMod.natCast_zmod_val]
    rw [this]
    apply hχ
    rw [← this]
    intro h0
    exact hc (hi (by rw [h0, map_zero]))
  have hi0 : χ (i 0) = 0 := by rw [map_zero, MulChar.map_zero]
  let K : Finset F := Finset.univ.image i
  have hcardK : K.card = p := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, ZMod.card]
  -- sum of χ over the prime field
  have hsumK : ∑ y ∈ K, χ y = ((p : ℂ) - 1) := by
    rw [Finset.sum_image (fun a _ b _ h => hi h)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hi0, zero_add]
    rw [Finset.sum_congr rfl (fun c hc => hχi c (Finset.ne_of_mem_erase hc))]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hsum0 : ∑ y : F, χ y = 0 := MulChar.sum_eq_zero_of_ne_one hχ1
  have hsumKc : ∑ y ∈ Finset.univ \ K, χ y = -((p : ℂ) - 1) := by
    have := Finset.sum_sdiff (f := χ) (Finset.subset_univ K)
    rw [hsum0, hsumK] at this
    linear_combination this
  -- the inner sum I x
  let I : F → ℂ := fun x => ∑ c : ZMod p, χ (i c - x)
  have hIK : ∀ x ∈ K, I x = (p : ℂ) - 1 := by
    intro x hx
    obtain ⟨c0, -, rfl⟩ := Finset.mem_image.mp hx
    show ∑ c : ZMod p, χ (i c - i c0) = _
    rw [← hsumK, Finset.sum_image (fun a _ b _ h => hi h)]
    simp_rw [← map_sub]
    exact Fintype.sum_equiv (Equiv.subRight c0) _ _ (fun _ => rfl)
  have hIKc : ∀ x, x ∉ K → I x = -1 := by
    intro x hx
    have hxr : ∀ c : ZMod p, x ≠ i c := fun c h => hx (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, h.symm⟩)
    let Φ : (ZMod p)ˣ × ZMod p → F := fun q => i (q.1 : ZMod p) * (i q.2 - x)
    have hΦinj : Function.Injective Φ := by
      rintro ⟨l, c⟩ ⟨l', c'⟩ h
      simp only [Φ] at h
      by_cases hl : (l : ZMod p) = l'
      · have hl' : l = l' := Units.ext hl
        subst hl'
        have hu : i (l : ZMod p) ≠ 0 := by
          rw [map_ne_zero_iff _ hi]; exact l.ne_zero
        have := mul_left_cancel₀ hu h
        have hc : c = c' := hi (by linear_combination this)
        rw [hc]
      · exfalso
        have hd : (l : ZMod p) - l' ≠ 0 := sub_ne_zero.mpr hl
        apply hxr (((l : ZMod p) * c - l' * c') / ((l : ZMod p) - l'))
        have hd' : i ((l : ZMod p) - l') ≠ 0 := by rw [map_ne_zero_iff _ hi]; exact hd
        rw [map_div₀, eq_div_iff hd']
        simp only [map_sub, map_mul] at h ⊢
        linear_combination -h
    have hΦK : ∀ q, Φ q ∉ K := by
      rintro ⟨l, c⟩ hq
      obtain ⟨d, -, hd⟩ := Finset.mem_image.mp hq
      apply hxr (c - d / l)
      have hu : i (l : ZMod p) ≠ 0 := by
        rw [map_ne_zero_iff _ hi]; exact l.ne_zero
      simp only [Φ] at hd
      rw [map_sub, map_div₀]
      field_simp
      linear_combination hd
    have himg : Finset.univ.image Φ = Finset.univ \ K := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hΦK q⟩
      · rw [Finset.card_image_of_injective _ hΦinj, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          hcardK, Finset.card_univ, Finset.card_univ, hcard, Fintype.card_prod, ZMod.card_units,
          ZMod.card]
        have : 1 ≤ p := hp.one_le
        rw [Nat.sub_mul, one_mul, pow_two]
    have hsumΦ : ∑ q : (ZMod p)ˣ × ZMod p, χ (Φ q) = ((p : ℂ) - 1) * I x := by
      rw [Fintype.sum_prod_type]
      simp only [Φ, map_mul]
      rw [Finset.sum_congr rfl (fun l _ => by rw [← Finset.mul_sum, hχi _ l.ne_zero, one_mul])]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units, nsmul_eq_mul,
        Nat.cast_sub hp.one_le, Nat.cast_one]
    have e : ((p : ℂ) - 1) * I x = -((p : ℂ) - 1) := by
      rw [← hsumΦ, ← hsumKc, ← himg, Finset.sum_image (fun a _ b _ h => hΦinj h)]
    have hp1 : ((p : ℂ) - 1) ≠ 0 := by
      have : (p : ℂ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
      exact sub_ne_zero.mpr this
    have e2 : ((p : ℂ) - 1) * (I x + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.mp e2 with h | h
    · exact absurd h hp1
    · linear_combination h
  -- T computed two ways
  let J : ℂ := ∑ a : F, χ a * χ (1 - a)
  have hT1 : ∑ x : F, χ x * I x = ((p : ℂ) - 1) * p := by
    rw [← Finset.sum_sdiff (Finset.subset_univ K)]
    have e1 : ∑ x ∈ Finset.univ \ K, χ x * I x = ∑ x ∈ Finset.univ \ K, χ x * (-1) :=
      Finset.sum_congr rfl (fun x hx => by rw [hIKc x (Finset.mem_sdiff.mp hx).2])
    have e2 : ∑ x ∈ K, χ x * I x = ∑ x ∈ K, χ x * ((p : ℂ) - 1) :=
      Finset.sum_congr rfl (fun x hx => by rw [hIK x hx])
    rw [e1, e2, ← Finset.sum_mul, ← Finset.sum_mul, hsumKc, hsumK]
    ring
  have hm1 : χ (-1) = 1 := by
    have := hχi (-1) (neg_ne_zero.mpr one_ne_zero)
    rwa [map_neg, map_one] at this
  have hinner : ∀ c : ZMod p, ∑ x : F, χ x * χ (i c - x) = if c = 0 then 0 else J := by
    intro c
    split_ifs with hc
    · subst hc
      rw [map_zero]
      have : ∀ x : F, χ x * χ (0 - x) = (χ * χ) x := by
        intro x
        rw [zero_sub, neg_eq_neg_one_mul, map_mul, hm1, one_mul, MulChar.mul_apply]
      simp_rw [this]
      exact MulChar.sum_eq_zero_of_ne_one h2
    · have hs : i c ≠ 0 := by rw [map_ne_zero_iff _ hi]; exact hc
      have hsu : IsUnit (i c) := isUnit_iff_ne_zero.mpr hs
      rw [← Fintype.sum_equiv (Equiv.mulLeft₀ (i c) hs) (fun a => χ (i c * a) * χ (i c - i c * a)) _
        (fun _ => rfl)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [show i c - i c * a = i c * (1 - a) by ring, map_mul, map_mul, hχi c hc, one_mul, one_mul]
  have hT2 : ∑ x : F, χ x * I x = ((p : ℂ) - 1) * J := by
    simp only [I, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), if_pos rfl, zero_add]
    rw [Finset.sum_congr rfl (fun c hc => if_neg (Finset.ne_of_mem_erase hc))]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, nsmul_eq_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hp1 : ((p : ℂ) - 1) ≠ 0 := by
    have : (p : ℂ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
    exact sub_ne_zero.mpr this
  have := hT1.symm.trans hT2
  exact (mul_left_cancel₀ hp1 this).symm

end OMA.W0J_mo_360029

theorem OMA.solution : type_of% @OMA.S_mo_360029_c2.main := by
  intro p F _ _ hp hcard χ hχ h2
  exact OMA.W0J_mo_360029.key p F hp hcard χ hχ h2
