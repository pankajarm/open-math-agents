import OMAStatements.S_mo_321729
import Mathlib

namespace OMA_H_S
open OMA.S_mo_321729

noncomputable def z {N : ℕ} [NeZero N] (k : ZMod N) : ℂ := (ZMod.toCircle k : ℂ)

lemma z_add {N : ℕ} [NeZero N] (k l : ZMod N) : z (k + l) = z k * z l := by
  simp [z, AddChar.map_add_eq_mul]

lemma z_norm {N : ℕ} [NeZero N] (k : ZMod N) : (z k).re * (z k).re + (z k).im * (z k).im = 1 := by
  have h : Complex.normSq (z k) = 1 := Circle.normSq_coe _
  simpa [Complex.normSq_apply] using h

lemma z_inj {N : ℕ} [NeZero N] (k l : ZMod N) (h : z k = z l) : k = l :=
  ZMod.injective_toCircle (Subtype.ext h)

lemma z_neg {N : ℕ} [NeZero N] (k : ZMod N) : z (-k) = (starRingEnd ℂ) (z k) := by
  unfold z
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma z_val {N : ℕ} [NeZero N] (k : ZMod N) :
    z k = Complex.exp (((2 * (k.val : ℝ) * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
  unfold z
  rw [ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

lemma z_re {N : ℕ} [NeZero N] (k : ZMod N) : (z k).re = Real.cos (2 * (k.val : ℝ) * Real.pi / N) := by
  rw [z_val, Complex.exp_ofReal_mul_I_re]

lemma z_im {N : ℕ} [NeZero N] (k : ZMod N) : (z k).im = Real.sin (2 * (k.val : ℝ) * Real.pi / N) := by
  rw [z_val, Complex.exp_ofReal_mul_I_im]

def qm (a b c d : ℝ) : Quaternion ℝ := ⟨a, b, c, d⟩
@[simp] lemma qm_re (a b c d : ℝ) : (qm a b c d).re = a := rfl
@[simp] lemma qm_i (a b c d : ℝ) : (qm a b c d).imI = b := rfl
@[simp] lemma qm_j (a b c d : ℝ) : (qm a b c d).imJ = c := rfl
@[simp] lemma qm_k (a b c d : ℝ) : (qm a b c d).imK = d := rfl

lemma bd (n : ℕ) (hn : 2 ≤ n) : Nat.card (BDElem n) = 4 * n ∧ (∀ x : BDElem n, inSU2 (bdEmbed n x)) ∧ Function.Injective (bdEmbed n) ∧ (∀ x y : BDElem n, bdEmbed n (bdMul n x y) = bdEmbed n x * bdEmbed n y ∧ bdEmbed n (bdInv n x) = star (bdEmbed n x)) ∧ (∃ cl : BDElem n → Fin (n + 3), Function.Surjective cl ∧ ∀ x y : BDElem n, bdConj n x y ↔ cl x = cl y) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hang : ∀ k : ZMod (2*n), (k.val : ℝ) * Real.pi / n = 2 * (k.val : ℝ) * Real.pi / ((2*n : ℕ) : ℝ) := by
    intro k
    have : (n:ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    push_cast
    field_simp
  have e1 : ∀ k, bdEmbed n (Sum.inl k) = qm (z k).re (z k).im 0 0 := by
    intro k
    simp only [bdEmbed, z_re, z_im, hang]
    rfl
  have e2 : ∀ k, bdEmbed n (Sum.inr k) = qm 0 0 (z k).re (z k).im := by
    intro k
    simp only [bdEmbed, z_re, z_im, hang]
    rfl
  have hzn : z (n : ZMod (2*n)) = -1 := by
    rw [z_val, ZMod.val_natCast_of_lt (by omega)]
    have : (n:ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    have h2 : (2 * (n : ℝ) * Real.pi / ((2*n : ℕ) : ℝ)) = Real.pi := by
      push_cast
      field_simp
    rw [h2, Complex.exp_pi_mul_I]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_sum, Nat.card_zmod]; omega
  · rintro (k | k)
    · have := z_norm k
      show Quaternion.normSq _ = 1
      rw [e1, Quaternion.normSq_def']
      simp only [qm_re, qm_i, qm_j, qm_k]
      nlinarith
    · have := z_norm k
      show Quaternion.normSq _ = 1
      rw [e2, Quaternion.normSq_def']
      simp only [qm_re, qm_i, qm_j, qm_k]
      nlinarith
  · rintro (k | k) (l | l) h
    · rw [e1, e1] at h
      have h1 := congrArg (fun t : Quaternion ℝ => t.re) h
      have h2 := congrArg (fun t : Quaternion ℝ => t.imI) h
      simp only [qm_re, qm_i] at h1 h2
      rw [z_inj k l (Complex.ext h1 h2)]
    · rw [e1, e2] at h
      have h1 := congrArg (fun t : Quaternion ℝ => t.re) h
      have h2 := congrArg (fun t : Quaternion ℝ => t.imI) h
      simp only [qm_re, qm_i] at h1 h2
      have := z_norm k
      rw [h1, h2] at this
      norm_num at this
    · rw [e2, e1] at h
      have h3 := congrArg (fun t : Quaternion ℝ => t.imJ) h
      have h4 := congrArg (fun t : Quaternion ℝ => t.imK) h
      simp only [qm_j, qm_k] at h3 h4
      have := z_norm k
      rw [h3, h4] at this
      norm_num at this
    · rw [e2, e2] at h
      have h1 := congrArg (fun t : Quaternion ℝ => t.imJ) h
      have h2 := congrArg (fun t : Quaternion ℝ => t.imK) h
      simp only [qm_j, qm_k] at h1 h2
      rw [z_inj k l (Complex.ext h1 h2)]
  · intro x y
    constructor
    · rcases x with k | k <;> rcases y with l | l <;>
        simp only [bdMul, e1, e2, sub_eq_add_neg, z_add, z_neg, hzn] <;>
        ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Complex.mul_re, Complex.mul_im] <;> ring
    · rcases x with k | k <;>
        simp only [bdInv, e1, e2, z_add, z_neg, hzn] <;>
        ext <;> simp
  · have hlt : ∀ x : ZMod (2*n), x.val < 2 * n := fun x => ZMod.val_lt x
    let cl : BDElem n → Fin (n+3) := fun x => match x with
      | Sum.inl k => ⟨min k.val (2*n - k.val), by have := hlt k; omega⟩
      | Sum.inr k => ⟨n + 1 + k.val % 2, by omega⟩
    refine ⟨cl, ?_, ?_⟩
    · rintro ⟨c, hc⟩
      by_cases h : c ≤ n
      · refine ⟨Sum.inl (c : ZMod (2*n)), ?_⟩
        apply Fin.ext
        show min (c : ZMod (2*n)).val (2*n - (c : ZMod (2*n)).val) = c
        rw [ZMod.val_natCast_of_lt (by omega)]; omega
      · refine ⟨Sum.inr ((c - (n+1) : ℕ) : ZMod (2*n)), ?_⟩
        apply Fin.ext
        show n + 1 + ((c - (n+1) : ℕ) : ZMod (2*n)).val % 2 = c
        rw [ZMod.val_natCast_of_lt (by omega)]; omega
    · have c1 : ∀ g k, bdMul n (bdMul n g (Sum.inl k)) (bdInv n g) = Sum.inl (match g with | Sum.inl _ => k | Sum.inr _ => -k) := by
        rintro (m | m) k
        · simp only [bdMul, bdInv]; congr 1; ring
        · simp only [bdMul, bdInv]; congr 1; ring
      have h2n : (n : ZMod (2*n)) + n = 0 := by
        have := ZMod.natCast_self (2*n)
        push_cast at this
        linear_combination this
      have c2 : ∀ g k, bdMul n (bdMul n g (Sum.inr k)) (bdInv n g) = Sum.inr (match g with | Sum.inl m => 2*m + k | Sum.inr m => 2*m - k) := by
        rintro (m | m) k
        · simp only [bdMul, bdInv]; congr 1; ring
        · simp only [bdMul, bdInv]; congr 1; linear_combination h2n
      have par : ∀ a b : ZMod (2*n), (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) a = (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) b ↔ a.val % 2 = b.val % 2 := by
        intro a b
        rw [ZMod.castHom_apply, ZMod.castHom_apply, ← ZMod.natCast_val, ← ZMod.natCast_val, ZMod.natCast_eq_natCast_iff']
      rintro (k | k) (l | l)
      · have hk := hlt k
        have hl := hlt l
        have key : (cl (Sum.inl k) = cl (Sum.inl l)) ↔ (l = k ∨ l = -k) := by
          simp only [cl, Fin.mk.injEq]
          rw [← (ZMod.val_injective (2*n)).eq_iff, ← (ZMod.val_injective (2*n)).eq_iff (a := l) (b := -k), ZMod.neg_val]
          split_ifs with h0
          · subst h0; simp only [ZMod.val_zero]; omega
          · have : k.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero k).1 h)
            omega
        rw [key]
        constructor
        · rintro ⟨g, hg⟩
          rw [c1] at hg
          injection hg with hg
          rcases g with m | m
          · exact Or.inl hg.symm
          · exact Or.inr hg.symm
        · rintro (h | h)
          · exact ⟨Sum.inl 0, by rw [c1, h]⟩
          · exact ⟨Sum.inr 0, by rw [c1, h]⟩
      · constructor
        · rintro ⟨g, hg⟩
          rw [c1] at hg
          cases hg
        · intro h
          have := congrArg Fin.val h
          simp only [cl] at this
          omega
      · constructor
        · rintro ⟨g, hg⟩
          rw [c2] at hg
          cases hg
        · intro h
          have := congrArg Fin.val h
          simp only [cl] at this
          omega
      · have key : (cl (Sum.inr k) = cl (Sum.inr l)) ↔ l.val % 2 = k.val % 2 := by
          simp only [cl, Fin.mk.injEq]; omega
        rw [key]
        constructor
        · rintro ⟨g, hg⟩
          rw [c2] at hg
          injection hg with hg
          rw [← par, ← hg]
          have t : (2 : ZMod 2) = 0 := by decide
          rcases g with m | m
          · simp only [map_add, map_mul, map_ofNat, t, zero_mul, zero_add]
          · simp only [map_sub, map_mul, map_ofNat, t, zero_mul, zero_sub, ZMod.neg_eq_self_mod_two]
        · intro h
          have hk := ZMod.natCast_zmod_val k
          have hl := ZMod.natCast_zmod_val l
          rcases le_total k.val l.val with hle | hle
          · refine ⟨Sum.inl (((l.val - k.val)/2 : ℕ) : ZMod (2*n)), ?_⟩
            rw [c2]
            congr 1
            have e : 2 * ((l.val - k.val)/2) + k.val = l.val := by omega
            have := congrArg (fun t : ℕ => (t : ZMod (2*n))) e
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
            rw [hk, hl] at this
            exact this
          · refine ⟨Sum.inl (-(((k.val - l.val)/2 : ℕ) : ZMod (2*n))), ?_⟩
            rw [c2]
            congr 1
            have e : 2 * ((k.val - l.val)/2) + l.val = k.val := by omega
            have := congrArg (fun t : ℕ => (t : ZMod (2*n))) e
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
            rw [hk, hl] at this
            linear_combination -this

lemma sq4 : ∀ x ∈ hurwitz24Int, x.1*x.1 + x.2.1*x.2.1 + x.2.2.1*x.2.2.1 + x.2.2.2*x.2.2.2 = 4 := by
  decide +kernel

lemma mk2 : ∀ a ∈ hurwitz24Int, ∀ b ∈ hurwitz24Int, hMul a b ∈ hurwitz24Int ∧
    2 * (hMul a b).1 = a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2 ∧
    2 * (hMul a b).2.1 = a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1 ∧
    2 * (hMul a b).2.2.1 = a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1 ∧
    2 * (hMul a b).2.2.2 = a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1 := by
  decide +kernel

def cl7 (t : ℤ × ℤ × ℤ × ℤ) : Fin 7 :=
  if t.1 = 2 then 0 else if t.1 = -2 then 1 else if t.1 = 0 then 2
  else if t.1 = 1 then (if t.2.1 * t.2.2.1 * t.2.2.2 = 1 then 3 else 4)
  else (if t.2.1 * t.2.2.1 * t.2.2.2 = 1 then 5 else 6)

lemma surj7 : ∀ c : Fin 7, ∃ x ∈ hurwitz24Int, cl7 x = c := by decide +kernel

lemma conj7 : ∀ x ∈ hurwitz24Int, ∀ y ∈ hurwitz24Int, (∃ g ∈ hurwitz24Int, hMul (hMul g x) (hInv g) = y) ↔ cl7 x = cl7 y := by
  decide +kernel

lemma inv7 : ∀ x ∈ hurwitz24Int, hInv x ∈ hurwitz24Int := by decide +kernel

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_321729.main := by
  refine ⟨?_, ?_, ?_, ?_, OMA_H_S.bd, ?_⟩
  · have b0 : OMA.S_mo_321729.basisIm 0 = OMA_H_S.qm 0 1 0 0 := rfl
    have b1 : OMA.S_mo_321729.basisIm 1 = OMA_H_S.qm 0 0 1 0 := rfl
    have b2 : OMA.S_mo_321729.basisIm 2 = OMA_H_S.qm 0 0 0 1 := rfl
    intro q hq
    unfold OMA.S_mo_321729.inSU2 at hq
    rw [Quaternion.normSq_def'] at hq
    refine ⟨?_, ?_, ?_⟩
    · intro a
      fin_cases a <;> constructor <;> simp [OMA.S_mo_321729.qDot, OMA.S_mo_321729.frameR, OMA.S_mo_321729.frameL, b0, b1, b2, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
    all_goals
      intro a b
      fin_cases a <;> fin_cases b <;> simp [OMA.S_mo_321729.qDot, OMA.S_mo_321729.frameR, OMA.S_mo_321729.frameL, b0, b1, b2, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> (try linear_combination hq) <;> ring
  · intro ξ q g
    simp [OMA.S_mo_321729.frameR, OMA.S_mo_321729.frameL, mul_assoc]
  · refine ⟨OMA_H_S.qm 0 1 0 0, OMA_H_S.qm 0 0 1 0, 1, ?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_321729.inSU2, Quaternion.normSq_def']
    · simp [OMA.S_mo_321729.inSU2]
    all_goals
      intro h
      have := congrArg (fun t : Quaternion ℝ => t.imK) h
      simp [OMA.S_mo_321729.frameR, OMA.S_mo_321729.frameL, Quaternion.imK_mul] at this
      norm_num at this
  · intro n hn cyc
    have : NeZero n := ⟨by omega⟩
    have e : ∀ k, cyc k = OMA_H_S.qm (OMA_H_S.z k).re (OMA_H_S.z k).im 0 0 := by
      intro k
      simp only [cyc, OMA_H_S.z_re, OMA_H_S.z_im]
      rfl
    have hm : ∀ k l : ZMod n, cyc (k + l) = cyc k * cyc l := by
      intro k l
      rw [e, e, e, OMA_H_S.z_add]
      ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Complex.mul_re, Complex.mul_im]
    have hs : ∀ k : ZMod n, OMA.S_mo_321729.inSU2 (cyc k) := by
      intro k
      have := OMA_H_S.z_norm k
      show Quaternion.normSq _ = 1
      rw [e, Quaternion.normSq_def']
      simp only [OMA_H_S.qm_re, OMA_H_S.qm_i, OMA_H_S.qm_j, OMA_H_S.qm_k]
      nlinarith
    refine ⟨Nat.card_zmod n, ?_, hs, fun k l => ⟨hm k l, ?_⟩⟩
    · intro k l h
      rw [e, e] at h
      have h1 := congrArg (fun t : Quaternion ℝ => t.re) h
      have h2 := congrArg (fun t : Quaternion ℝ => t.imI) h
      simp only [OMA_H_S.qm_re, OMA_H_S.qm_i] at h1 h2
      exact OMA_H_S.z_inj k l (Complex.ext h1 h2)
    · rw [← hm, add_comm, hm, mul_assoc, Quaternion.self_mul_star, hs k]
      simp
  · refine ⟨rfl, by unfold OMA.S_mo_321729.hurwitz24Int; decide +kernel, ?_, ?_, ?_, OMA_H_S.cl7, OMA_H_S.surj7, OMA_H_S.conj7⟩
    · intro x hx
      have h := congrArg (fun t : ℤ => (t : ℝ)) (OMA_H_S.sq4 x hx)
      push_cast at h
      show Quaternion.normSq _ = 1
      have e : OMA.S_mo_321729.hurwitzToQ x = OMA_H_S.qm ((x.1 : ℝ) / 2) ((x.2.1 : ℝ) / 2) ((x.2.2.1 : ℝ) / 2) ((x.2.2.2 : ℝ) / 2) := rfl
      rw [e, Quaternion.normSq_def']
      simp only [OMA_H_S.qm_re, OMA_H_S.qm_i, OMA_H_S.qm_j, OMA_H_S.qm_k]
      linear_combination h / 4
    · intro x hx y hy
      obtain ⟨hm, h1, h2, h3, h4⟩ := OMA_H_S.mk2 x hx y hy
      refine ⟨hm, ?_⟩
      replace h1 := congrArg (fun t : ℤ => (t : ℝ)) h1
      replace h2 := congrArg (fun t : ℤ => (t : ℝ)) h2
      replace h3 := congrArg (fun t : ℤ => (t : ℝ)) h3
      replace h4 := congrArg (fun t : ℤ => (t : ℝ)) h4
      push_cast at h1 h2 h3 h4
      have e : ∀ x, OMA.S_mo_321729.hurwitzToQ x = OMA_H_S.qm ((x.1 : ℝ) / 2) ((x.2.1 : ℝ) / 2) ((x.2.2.1 : ℝ) / 2) ((x.2.2.2 : ℝ) / 2) := fun _ => rfl
      simp only [e]
      ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      · linear_combination h1 / 4
      · linear_combination h2 / 4
      · linear_combination h3 / 4
      · linear_combination h4 / 4
    · intro x hx
      refine ⟨OMA_H_S.inv7 x hx, ?_⟩
      have e : ∀ x, OMA.S_mo_321729.hurwitzToQ x = OMA_H_S.qm ((x.1 : ℝ) / 2) ((x.2.1 : ℝ) / 2) ((x.2.2.1 : ℝ) / 2) ((x.2.2.2 : ℝ) / 2) := fun _ => rfl
      simp only [e]
      ext <;> simp [OMA.S_mo_321729.hInv, neg_div]
