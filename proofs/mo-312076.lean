import OMAStatements.S_mo_312076
import Mathlib

namespace OMA_H_312076
open OMA.S_mo_312076 Finset

lemma lower {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) (hp : 0 < p) (w : ι → ℕ) (f : ℝ)
    (hf : BoxBound p w f) (u u' : ι) (hne : u ≠ u') (heq : w u = w u') : 1 / 4 ≤ f := by
  have key := hf (fun v => if v = u' then 1 / 2 else 0) (fun v => if v = u then 1 / 2 else 1) (by
    intro v
    by_cases h1 : v = u
    · subst h1; simp [hne]; norm_num
    · by_cases h2 : v = u'
      · subst h2; simp [h1]; norm_num
      · simp [h1, h2])
  have hc : ((range p).filter fun j => ∀ i,
        (((j * w i) % p : ℕ) : ℝ) / p ∈ Set.Ico ((fun v => if v = u' then (1:ℝ) / 2 else 0) i)
          ((fun v => if v = u then (1:ℝ) / 2 else 1) i)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ hj
    have a1 := hj u
    have a2 := hj u'
    simp only [hne, if_true, if_false, Set.mem_Ico, Ne.symm hne] at a1 a2
    rw [heq] at a1
    linarith [a1.2, a2.1]
  have hprod : ∏ v, ((fun v => if v = u then (1:ℝ) / 2 else 1) v
      - (fun v => if v = u' then (1:ℝ) / 2 else 0) v) = 1 / 4 := by
    have : ∀ v, ((fun v => if v = u then (1:ℝ) / 2 else 1) v
      - (fun v => if v = u' then (1:ℝ) / 2 else 0) v) =
        (if v = u then (1:ℝ) / 2 else 1) * (if v = u' then (1:ℝ) / 2 else 1) := by
      intro v
      by_cases h1 : v = u
      · subst h1; simp [hne]
      · by_cases h2 : v = u'
        · subst h2; simp [h1]; norm_num
        · simp [h1, h2]
    rw [Finset.prod_congr rfl (fun v _ => this v), Finset.prod_mul_distrib]
    simp; norm_num
  rw [hc, hprod] at key
  simp at key
  linarith

lemma rpow_half (f : ℝ) (hf : 1 / 4 ≤ f) (t : ℕ) (ht : 1 ≤ t) : 1 / 2 ≤ f ^ ((2 : ℝ) ^ t)⁻¹ := by
  have h2t : (2:ℝ) ≤ (2:ℝ) ^ t := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
  have he : ((2 : ℝ) ^ t)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  have hpos : (0:ℝ) < ((2 : ℝ) ^ t)⁻¹ := by positivity
  calc (1:ℝ) / 2 = (1 / 4 : ℝ) ^ ((1:ℝ) / 2) := by
        rw [show (1/4 : ℝ) = (1/2) ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ (1 / 4 : ℝ) ^ ((2 : ℝ) ^ t)⁻¹ :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he
    _ ≤ f ^ ((2 : ℝ) ^ t)⁻¹ := Real.rpow_le_rpow (by norm_num) hf hpos.le

lemma tensor_swap {t k : ℕ} (a : Fin t → Bool → ℕ) (u : Index t k) (j0 j1 : Fin k) :
    tensor a (u ∘ Equiv.swap j0 j1) = tensor a u := by
  unfold tensor
  exact Equiv.prod_comp (Equiv.swap j0 j1) (fun j => ∏ i, a i (u j i))

lemma exists_u (t k p : ℕ) (hk : 2 ≤ k) (ht : k < t) (hp : p.Prime) (a : Fin t → Bool → ℕ)
    (hco : ∀ i b j c, (i, b) ≠ (j, c) → Nat.Coprime (a i b) (a j c)) :
    ∃ u : Index t k, u ⟨0, by omega⟩ ≠ u ⟨1, by omega⟩ ∧ ¬ p ∣ tensor a u := by
  have two : ∀ i b j c, (i, b) ≠ (j, c) → p ∣ a i b → p ∣ a j c → False := by
    intro i b j c hne h1 h2
    have := Nat.dvd_gcd h1 h2
    rw [hco i b j c hne] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have good : ∀ i, ∃ b, ¬ p ∣ a i b := by
    intro i
    by_contra h
    push_neg at h
    exact two i true i false (by simp) (h true) (h false)
  choose g hg using good
  have i0ex : ∃ i0 : Fin t, ∀ b, ¬ p ∣ a i0 b := by
    by_contra h
    push_neg at h
    obtain ⟨b0, h0⟩ := h ⟨0, by omega⟩
    obtain ⟨b1, h1⟩ := h ⟨1, by omega⟩
    exact two _ _ _ _ (by simp) h0 h1
  obtain ⟨i0, hi0⟩ := i0ex
  refine ⟨fun j i => if i = i0 then decide (j = ⟨0, by omega⟩) else g i, ?_, ?_⟩
  · intro h
    have := congrFun h i0
    simp at this
  · unfold tensor
    rw [Prime.dvd_finset_prod_iff hp.prime]
    push_neg
    intro j _
    rw [Prime.dvd_finset_prod_iff hp.prime]
    push_neg
    intro i _
    by_cases hi : i = i0
    · subst hi; simp only [if_true]; exact hi0 _
    · simp only [hi, if_false]; exact hg i

end OMA_H_312076

open OMA_H_312076 in
theorem OMA.solution : type_of% @OMA.S_mo_312076.main := by
  intro t k p hk ht hp a hco w f hf
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu, hW⟩ := exists_u t k p hk ht hp a hco
  set u' : OMA.S_mo_312076.Index t k := u ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ with hu'
  have hne : u ≠ u' := by
    intro h
    apply hu
    have := congrFun h ⟨0, by omega⟩
    rw [this, hu']
    simp
  have heq : w u = w u' := (tensor_swap a u _ _).symm
  have hp0 : 0 < p := hp.pos
  have hf4 : 1 / 4 ≤ f := lower p hp0 w f hf u u' hne heq
  refine ⟨hf4, ?_⟩
  have hb := rpow_half f hf4 t (by omega)
  set s : ℕ := (p + 1) / 2 with hs
  have hs1 : 2 * s ≤ p + 1 := by omega
  have hs2 : p ≤ 2 * s := by omega
  have hs3 : 0 < s := by omega
  have hs4 : s < p := by have := hp.two_le; omega
  have hWz : ((w u : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hW
  have hsz : ((s : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact absurd (Nat.le_of_dvd hs3 h) (by omega)
  set m : ZMod p := (s : ZMod p) * ((w u : ℕ) : ZMod p)⁻¹ with hm
  have hmW : m * ((w u : ℕ) : ZMod p) = (s : ZMod p) := by
    rw [hm, mul_assoc, inv_mul_cancel₀ hWz, mul_one]
  have hpr : (p : ℝ) * (1 / 2) ≤ p * f ^ ((2 : ℝ) ^ t)⁻¹ :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  refine ⟨m, fun v => if v = u then (s : ℤ) else if v = u' then (s : ℤ) - p
      else (m * ((w v : ℕ) : ZMod p)).valMinAbs, ?_, ?_, ?_, ?_⟩
  · rw [hm]; exact mul_ne_zero hsz (inv_ne_zero hWz)
  · intro v
    by_cases h1 : v = u
    · subst h1; simp only [if_true]; rw [hmW]; simp
    · by_cases h2 : v = u'
      · subst h2; simp only [h1, if_true, if_false]; rw [← heq, hmW]; simp
      · simp only [h1, h2, if_false]; exact ZMod.coe_valMinAbs _
  · intro v
    have hsR1 : (2:ℝ) * s ≤ p + 1 := by exact_mod_cast hs1
    have hsR2 : (p:ℝ) ≤ 2 * s := by exact_mod_cast hs2
    have hsR3 : (0:ℝ) ≤ s := by positivity
    by_cases h1 : v = u
    · subst h1; simp only [if_true]
      push_cast
      rw [abs_of_nonneg hsR3]; linarith
    · by_cases h2 : v = u'
      · subst h2; simp only [h1, if_true, if_false]
        push_cast
        rw [abs_le]; constructor <;> linarith
      · simp only [h1, h2, if_false]
        have := ZMod.valMinAbs_mem_Ioc (m * ((w v : ℕ) : ZMod p))
        obtain ⟨l1, l2⟩ := this
        have r1 : (-(p:ℝ)) < ((m * ((w v : ℕ) : ZMod p)).valMinAbs : ℝ) * 2 := by exact_mod_cast l1
        have r2 : ((m * ((w v : ℕ) : ZMod p)).valMinAbs : ℝ) * 2 ≤ p := by exact_mod_cast l2
        rw [abs_le]; constructor <;> linarith
  · refine ⟨u, u', ?_⟩
    simp only [if_true, Ne.symm hne, if_false]
    rw [← heq]
    have hWpos : (0:ℝ) < (w u : ℝ) := by
      have : w u ≠ 0 := by intro h0; apply hW; show p ∣ w u; rw [h0]; exact dvd_zero p
      exact_mod_cast Nat.pos_of_ne_zero this
    intro h
    have : ((p:ℤ) : ℝ) * w u = 0 := by push_cast at h ⊢; linarith
    have hp' : ((p:ℤ):ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact absurd this (mul_ne_zero hp' hWpos.ne')
