import OMAStatements.S_mo_433350
import Mathlib

namespace OMA_H_S
open Polynomial OMA.S_mo_433350

lemma mem_iff (n k : ℕ) (u : F) : u ∈ fdeg n k ↔ (∀ i, u.1.coeff i ≠ 0 → 2 * i = k) ∧ ∀ i, u.2.coeff i ≠ 0 → 2 * i + (2 * n + 1) = k := Iff.rfl

lemma mulco (p q : ℚ[X]) (m : ℕ) (h : (p*q).coeff m ≠ 0) : ∃ a b, a + b = m ∧ p.coeff a ≠ 0 ∧ q.coeff b ≠ 0 := by
  rw [coeff_mul] at h
  obtain ⟨x, hx, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x.1, x.2, Finset.HasAntidiagonal.mem_antidiagonal.1 hx, left_ne_zero_of_mul h', right_ne_zero_of_mul h'⟩

lemma mono1 (n i : ℕ) (a : ℚ) : ((monomial i a, 0) : F) ∈ fdeg n (2*i) := by
  rw [mem_iff]; refine ⟨fun j hj => ?_, fun j hj => by simp at hj⟩
  simp only [coeff_monomial] at hj
  split_ifs at hj with h
  · omega
  · exact absurd rfl hj

lemma mono2 (n i : ℕ) (a : ℚ) : ((0, monomial i a) : F) ∈ fdeg n (2*i+(2*n+1)) := by
  rw [mem_iff]; refine ⟨fun j hj => by simp at hj, fun j hj => ?_⟩
  simp only [coeff_monomial] at hj
  split_ifs at hj with h
  · omega
  · exact absurd rfl hj

lemma even2 {n k : ℕ} {u : F} (h : u ∈ fdeg n k) (hk : k % 2 = 0) : u.2 = 0 := by
  ext i; rw [coeff_zero]; by_contra hc; have := h.2 i hc; omega

lemma odd1 {n k : ℕ} {u : F} (h : u ∈ fdeg n k) (hk : k % 2 = 1) : u.1 = 0 := by
  ext i; rw [coeff_zero]; by_contra hc; have := h.1 i hc; omega

lemma cdga (n : ℕ) (c : ℚ) : IsCDGA (Sul n c) := by
  constructor
  · intro k
    change Disjoint (fdeg n k) (⨆ j, ⨆ (_ : j ≠ k), fdeg n j)
    let W : Submodule ℚ F :=
      { carrier := {u | (∀ i, 2*i = k → u.1.coeff i = 0) ∧ ∀ i, 2*i+(2*n+1) = k → u.2.coeff i = 0}
        add_mem' := by
          intro a b ha hb
          exact ⟨fun i hi => by simp [ha.1 i hi, hb.1 i hi], fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
        zero_mem' := by simp
        smul_mem' := by
          intro r a ha
          exact ⟨fun i hi => by simp [ha.1 i hi], fun i hi => by simp [ha.2 i hi]⟩ }
    have hW : (⨆ j, ⨆ (_ : j ≠ k), fdeg n j) ≤ W := by
      refine iSup₂_le fun j hj u hu => ⟨fun i hi => ?_, fun i hi => ?_⟩
      · by_contra h; have := hu.1 i h; omega
      · by_contra h; have := hu.2 i h; omega
    rw [Submodule.disjoint_def]
    intro u hu hu'
    have h' := hW hu'
    refine Prod.ext ?_ ?_
    · ext i; rw [Prod.fst_zero, coeff_zero]; by_contra h; exact h (h'.1 i (hu.1 i h))
    · ext i; rw [Prod.snd_zero, coeff_zero]; by_contra h; exact h (h'.2 i (hu.2 i h))
  · change (⨆ k, fdeg n k) = ⊤
    rw [eq_top_iff]
    rintro ⟨p, q⟩ -
    have h1 : ∀ p : ℚ[X], ((p, 0) : F) ∈ ⨆ k, fdeg n k := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simpa using add_mem ha hb
      | monomial i a => exact Submodule.mem_iSup_of_mem _ (mono1 n i a)
    have h2 : ∀ p : ℚ[X], ((0, p) : F) ∈ ⨆ k, fdeg n k := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simpa using add_mem ha hb
      | monomial i a => exact Submodule.mem_iSup_of_mem _ (mono2 n i a)
    simpa using add_mem (h1 p) (h2 q)
  · intro i j u hu v hv
    change (u.1 * v.1, u.1 * v.2 + u.2 * v.1) ∈ fdeg n (i+j)
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := mulco _ _ _ hm
      have := hu.1 a ha; have := hv.1 b hb; omega
    · change (u.1 * v.2 + u.2 * v.1).coeff m ≠ 0 at hm
      rw [coeff_add] at hm
      by_cases h : (u.1 * v.2).coeff m = 0
      · rw [h, zero_add] at hm
        obtain ⟨a, b, hab, ha, hb⟩ := mulco _ _ _ hm
        have := hu.2 a ha; have := hv.1 b hb; omega
      · obtain ⟨a, b, hab, ha, hb⟩ := mulco _ _ _ h
        have := hu.1 a ha; have := hv.2 b hb; omega
  · change ((1, 0) : F) ∈ fdeg n 0
    have := mono1 n 0 1
    simpa using this
  · intro u
    change @Eq F (1 * u.1, 1 * u.2 + 0 * u.1) u
    rw [one_mul, one_mul, zero_mul, add_zero]
    exact rfl
  · intro u v w
    change ((u.1*v.1)*w.1, (u.1*v.1)*w.2 + (u.1*v.2+u.2*v.1)*w.1) = (u.1*(v.1*w.1), u.1*(v.1*w.2+v.2*w.1) + u.2*(v.1*w.1))
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · intro i j u hu v hv
    change (u.1 * v.1, u.1 * v.2 + u.2 * v.1) = (-1 : ℚ) ^ (i * j) • ((v.1 * u.1, v.1 * u.2 + v.2 * u.1) : F)
    by_cases h : i % 2 = 1 ∧ j % 2 = 1
    · simp [odd1 hu h.1, odd1 hv h.2]
    · have : Even (i*j) := by
        rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]; omega
      rw [this.neg_one_pow, one_smul]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · intro i u hu
    change (c • (u.2 * X ^ (n + 1)), (0:ℚ[X])) ∈ fdeg n (i+1)
    refine ⟨fun m hm => ?_, fun m hm => by simp at hm⟩
    change (c • (u.2 * X ^ (n + 1))).coeff m ≠ 0 at hm
    rw [coeff_smul, coeff_mul_X_pow'] at hm
    split_ifs at hm with h
    · have h' : u.2.coeff (m - (n+1)) ≠ 0 := fun e => hm (by simp [e])
      have := hu.2 _ h'; omega
    · simp at hm
  · intro u
    change @Eq F (c • ((0:ℚ[X]) * X ^ (n + 1)), (0:ℚ[X])) (0, 0)
    simp
  · intro i u hu v
    change @Eq F (c • ((u.1*v.2+u.2*v.1) * X ^ (n + 1)), (0:ℚ[X]))
      (((c • (u.2 * X ^ (n + 1))) * v.1, (c • (u.2 * X ^ (n + 1))) * v.2 + 0 * v.1) +
      (-1 : ℚ) ^ i • ((u.1 * (c • (v.2 * X ^ (n + 1))), u.1 * 0 + u.2 * (c • (v.2 * X ^ (n + 1)))) : F))
    rcases Nat.even_or_odd i with h | h
    · have e := even2 hu (Nat.even_iff.1 h)
      rw [h.neg_one_pow, one_smul, e]
      simp only [mul_zero, zero_mul, add_zero, zero_add, smul_zero, Prod.smul_mk, Prod.mk_add_mk]
      refine Prod.ext ?_ ?_ <;> dsimp only
      all_goals (try erw [Prod.neg_mk])
      all_goals (erw [Prod.mk_add_mk])
      all_goals (dsimp only)
      all_goals (simp only [smul_eq_C_mul, mul_zero, zero_mul, add_zero, zero_add, neg_zero])
      all_goals (try ring)
    · have e := odd1 hu (Nat.odd_iff.1 h)
      rw [h.neg_one_pow, neg_one_smul, e]
      simp only [mul_zero, zero_mul, add_zero, zero_add, smul_zero, Prod.smul_mk, Prod.mk_add_mk]
      refine Prod.ext ?_ ?_ <;> dsimp only
      all_goals (try erw [Prod.neg_mk])
      all_goals (erw [Prod.mk_add_mk])
      all_goals (dsimp only)
      all_goals (simp only [smul_eq_C_mul, mul_zero, zero_mul, add_zero, zero_add, neg_zero])
      all_goals (try ring)

lemma xpos (n i : ℕ) (a : ℚ) (c : ℚ) : ((monomial (i+1) a, 0) : F) ∈ pos (Sul n c) := by
  have h : ((monomial (i+1) a, 0) : F) ∈ fdeg n ((2*i+1)+1) := by
    have := mono1 n (i+1) a
    rwa [show 2*(i+1) = (2*i+1)+1 by ring] at this
  exact Submodule.mem_iSup_of_mem (p := fun k => (Sul n c).deg (k+1)) (2*i+1) h

lemma in3 (n : ℕ) (c : ℚ) (p : ℚ[X]) : ((p * X^3, 0) : F) ∈ pos3 (Sul n c) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    have := add_mem ha hb
    have e : (((a+b) * X^3, 0) : F) = ((a * X^3, 0) : F) + (b * X^3, 0) := by
      rw [Prod.mk_add_mk, add_mul, add_zero]
    rw [e]; exact this
  | monomial i a =>
    refine Submodule.subset_span ⟨_, xpos n 0 a c, _, xpos n 0 1 c, _, xpos n i 1 c, ?_⟩
    change _ = fmul (fmul _ _) _
    simp only [fmul, LinearMap.mk₂_apply]
    refine Prod.ext ?_ (by simp)
    simp only [monomial_mul_monomial, X_pow_eq_monomial]
    congr 2
    · omega
    · ring

lemma in2 (n : ℕ) (c : ℚ) (p : ℚ[X]) : ((p * X^2, 0) : F) ∈ pos2 (Sul n c) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    have := add_mem ha hb
    have e : (((a+b) * X^2, 0) : F) = ((a * X^2, 0) : F) + (b * X^2, 0) := by
      rw [Prod.mk_add_mk, add_mul, add_zero]
    rw [e]; exact this
  | monomial i a =>
    refine Submodule.subset_span ⟨_, xpos n 0 a c, _, xpos n i 1 c, ?_⟩
    change _ = fmul _ _
    simp only [fmul, LinearMap.mk₂_apply]
    refine Prod.ext ?_ (by simp)
    simp only [monomial_mul_monomial, X_pow_eq_monomial]
    congr 2
    · omega

def P (m : ℕ) (S : DGA) : Prop := ∀ w ∈ S.deg m, S.d w = 0 → ∃ v, S.d v = w

lemma inv (m : ℕ) (S T : DGA) (h : Equivalent S T) : P m S ↔ P m T := by
  induction h with
  | rel S T h =>
    obtain ⟨f, _, _, hdeg, hd, hinj, hsur⟩ := h
    constructor
    · intro hP w hw hdw
      obtain ⟨u, hu, hdu, v, hv⟩ := hsur m w hw hdw
      obtain ⟨v', hv'⟩ := hP u hu hdu
      refine ⟨f v' + v, ?_⟩
      rw [map_add, ← hd, hv', ← hv]; abel
    · intro hP u hu hdu
      exact hinj m u hu hdu (hP (f u) (hdeg m u hu) (by rw [← hd, hdu, map_zero]))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end OMA_H_S

open Polynomial OMA.S_mo_433350 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_433350.main := by
  refine ⟨cdga, ?_, ?_, ?_⟩
  · intro n hn c hc
    have h3 : ∀ c' : ℚ, ∀ u, (Sul n c').d u ∈ pos3 (Sul n c') := by
      intro c' u
      change (c' • (u.2 * X ^ (n + 1)), (0:ℚ[X])) ∈ pos3 (Sul n c')
      have e : c' • (u.2 * X ^ (n + 1)) = (c' • (u.2 * X^(n-2))) * X^3 := by
        rw [smul_mul_assoc, mul_assoc, ← pow_add, show n-2+3 = n+1 by omega]
      rw [e]; exact in3 _ _ _
    refine ⟨h3 0, h3 c, fun h => ?_⟩
    have hc' : P (2*n+2) (Sul n c) := by
      intro w hw _
      have hw2 : w.2 = 0 := even2 (n := n) (k := 2*n+2) hw (by omega)
      have hw1 : w.1 = monomial (n+1) (w.1.coeff (n+1)) := by
        ext i
        rw [coeff_monomial]
        split_ifs with hi
        · rw [hi]
        · by_contra hne
          have := hw.1 i hne
          omega
      refine ⟨((0, C (w.1.coeff (n+1) / c)) : F), ?_⟩
      change (c • (C (w.1.coeff (n+1) / c) * X ^ (n + 1)), (0:ℚ[X])) = w
      refine Prod.ext ?_ hw2.symm
      dsimp only
      conv_rhs => rw [hw1]
      rw [C_mul_X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_div_cancel₀ _ hc]
    have h0 := (inv (2*n+2) _ _ h).2 hc'
    have hx : ((monomial (n+1) 1, 0) : F) ∈ fdeg n (2*n+2) := by
      have := mono1 n (n+1) 1
      rwa [show 2*(n+1) = 2*n+2 by ring] at this
    obtain ⟨v, hv⟩ := h0 _ hx (by
      change ((0:ℚ) • ((0:ℚ[X]) * X ^ (n + 1)), (0:ℚ[X])) = 0
      simp
      try exact rfl)
    change ((0:ℚ) • (v.2 * X ^ (n + 1)), (0:ℚ[X])) = (monomial (n+1) 1, 0) at hv
    have := congrArg (fun z : F => z.1.coeff (n+1)) hv
    simp at this
  · intro n hn c
    refine ⟨?_, ?_⟩
    · intro u
      change (c • (u.2 * X ^ (n + 1)), (0:ℚ[X])) ∈ pos2 (Sul n c)
      have e : c • (u.2 * X ^ (n + 1)) = (c • (u.2 * X^(n-1))) * X^2 := by
        rw [smul_mul_assoc, mul_assoc, ← pow_add, show n-1+2 = n+1 by omega]
      rw [e]; exact in2 _ _ _
    · intro c' hc hc'
      let f : ℚ → (F →ₗ[ℚ] F) := fun r => LinearMap.prodMap LinearMap.id (r • LinearMap.id)
      have fa : ∀ r u, f r u = (u.1, r • u.2) := fun r u => rfl
      have fg : ∀ u, f (c/c') (f (c'/c) u) = u := by
        intro u
        simp only [fa, smul_smul]
        rw [show c/c' * (c'/c) = 1 by field_simp, one_smul]
      have gf : ∀ u, f (c'/c) (f (c/c') u) = u := by
        intro u
        simp only [fa, smul_smul]
        rw [show c'/c * (c/c') = 1 by field_simp, one_smul]
      have fdg : ∀ k r, ∀ u ∈ fdeg n k, f r u ∈ fdeg n k := by
        intro k r u hu
        refine ⟨hu.1, fun i hi => hu.2 i fun e => hi ?_⟩
        change (r • u.2).coeff i = 0
        simp [e]
      have hd : ∀ u, f (c/c') (fd n c u) = fd n c' (f (c/c') u) := by
        intro u
        change (c • (u.2 * X ^ (n + 1)), (c/c') • (0:ℚ[X])) = (c' • (((c/c') • u.2) * X ^ (n + 1)), (0:ℚ[X]))
        rw [smul_zero, smul_mul_assoc, smul_smul, mul_div_cancel₀ _ hc']
      refine ⟨f (c/c'), ?_, ?_, fun k u hu => fdg k _ u hu, hd, ?_, ?_⟩
      · change ((1:ℚ[X]), (c/c') • (0:ℚ[X])) = (1, 0)
        rw [smul_zero]
      · intro u v
        change (u.1*v.1, (c/c') • (u.1*v.2+u.2*v.1)) = (u.1*v.1, u.1*((c/c') • v.2) + ((c/c') • u.2)*v.1)
        rw [smul_add, mul_smul_comm, smul_mul_assoc]
      · rintro k u _ _ ⟨w, hw⟩
        change F at w u
        change fd n c' w = f (c/c') u at hw
        refine ⟨f (c'/c) w, ?_⟩
        change fd n c (f (c'/c) w) = u
        have : f (c/c') (fd n c (f (c'/c) w)) = f (c/c') u := by
          rw [hd, fg]; exact hw
        have := congrArg (f (c'/c)) this
        rwa [gf, gf] at this
      · intro k w hw hdw
        change F at w
        change fd n c' w = 0 at hdw
        refine ⟨f (c'/c) w, fdg k _ w hw, ?_, 0, ?_⟩
        · change fd n c (f (c'/c) w) = 0
          have : f (c/c') (fd n c (f (c'/c) w)) = 0 := by
            rw [hd, fg]; exact hdw
          have := congrArg (f (c'/c)) this
          rwa [gf, map_zero] at this
        · change w - f (c/c') (f (c'/c) w) = fd n c' 0
          rw [fg, sub_self, map_zero]
  · intro c hc
    refine ⟨((0, 1) : F), fun h => ?_⟩
    have hpos : pos (Sul 1 c) ≤ (LinearMap.ker ((lcoeff ℚ 0).comp (LinearMap.fst ℚ ℚ[X] ℚ[X])) : Submodule ℚ F) := by
      refine iSup_le fun k u hu => ?_
      change u.1.coeff 0 = 0
      by_contra hne
      have := hu.1 0 hne
      omega
    have h3 : pos3 (Sul 1 c) ≤ (LinearMap.ker ((lcoeff ℚ 2).comp (LinearMap.fst ℚ ℚ[X] ℚ[X])) : Submodule ℚ F) := by
      refine Submodule.span_le.2 ?_
      rintro w ⟨u, hu, v, hv, t, ht, rfl⟩
      change (u.1 * v.1 * t.1).coeff 2 = 0
      have a : X ∣ u.1 := X_dvd_iff.2 (hpos hu)
      have b : X ∣ v.1 := X_dvd_iff.2 (hpos hv)
      have d : X ∣ t.1 := X_dvd_iff.2 (hpos ht)
      have : (X:ℚ[X])^3 ∣ u.1 * v.1 * t.1 := by
        rw [pow_succ, pow_two]; exact mul_dvd_mul (mul_dvd_mul a b) d
      exact X_pow_dvd_iff.1 this 2 (by norm_num)
    have := h3 h
    change (c • ((1:ℚ[X]) * X ^ (1 + 1))).coeff 2 = 0 at this
    simp at this
    exact hc this
