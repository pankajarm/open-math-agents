import OMAStatements.S_mo_232814
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

open OMA.S_mo_232814 Polynomial

namespace OMA.P_mo_232814

/-! ### Part 1: Unipotent group action and single-generator criterion -/

lemma unipShift_zero {K : Type*} [CommRing K] (f : Polynomial K) :
    unipShift (0 : K) f = f := by
  simp [unipShift]

lemma unipShift_comp {K : Type*} [CommRing K] (a b : K) (f : Polynomial K) :
    unipShift a (unipShift b f) = unipShift (a + b) f := by
  unfold unipShift
  rw [Polynomial.comp_assoc]
  congr 1
  simp [map_add]; ring

lemma unipShift_natDegree_le {K : Type*} [CommRing K] (a : K) (k : ℕ) (f : Polynomial K)
    (hf : f.natDegree ≤ k) : (unipShift a f).natDegree ≤ k := by
  unfold unipShift
  have h1 : (f.comp (X + C a)).natDegree ≤ f.natDegree * (X + C a).natDegree :=
    Polynomial.natDegree_comp_le
  have h2 : (X + C a : Polynomial K).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp [Polynomial.natDegree_X_le]
  calc (f.comp (X + C a)).natDegree
      ≤ f.natDegree * (X + C a).natDegree := h1
    _ ≤ f.natDegree * 1 := Nat.mul_le_mul_left _ h2
    _ = f.natDegree := mul_one _
    _ ≤ k := hf

lemma isUnipInvariant_iff (p : ℕ) [hp : Fact p.Prime] {K : Type*} [CommRing K] (f : Polynomial K) :
    IsUnipInvariant p f ↔ unipShift (1 : K) f = f := by
  constructor
  · intro h
    have h1 := h 1
    have hval : ((1 : ZMod p).val : K) = 1 := by
      have hp1 : 1 < p := hp.out.one_lt
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1, Nat.cast_one]
    rwa [hval] at h1
  · intro h1 a
    have hnat : ∀ n : ℕ, unipShift (n : K) f = f := by
      intro n
      induction n with
      | zero => simpa using unipShift_zero f
      | succ n ih =>
        rw [Nat.cast_succ, add_comm, ← unipShift_comp, ih, h1]
    exact hnat a.val

/-! ### Part 2: Artin–Schreier Invariant Theorem -/

lemma artinSchreier_natDegree (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] :
    (artinSchreier K p).natDegree = p := by
  unfold artinSchreier
  have hlt : (X : Polynomial K).natDegree < (X ^ p : Polynomial K).natDegree := by
    simp [hp.out.one_lt]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
  simp

lemma artinSchreier_monic (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] :
    (artinSchreier K p).Monic := by
  unfold artinSchreier
  have hlt : (X : Polynomial K).natDegree < (X ^ p : Polynomial K).natDegree := by
    simp [hp.out.one_lt]
  exact (Polynomial.monic_X_pow p).sub_of_left (by
    simp [Polynomial.degree_X, Polynomial.degree_X_pow, hp.out.one_lt])

lemma artinSchreier_ne_zero (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] :
    artinSchreier K p ≠ 0 :=
  (artinSchreier_monic p K).ne_zero

lemma unipShift_one_artinSchreier (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [CharP K p] :
    unipShift (1 : K) (artinSchreier K p) = artinSchreier K p := by
  unfold unipShift artinSchreier
  rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, map_one,
      add_pow_char, one_pow]
  ring

lemma unipShift_comp_artinSchreier (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [CharP K p]
    (g : Polynomial K) :
    unipShift (1 : K) (g.comp (artinSchreier K p)) = g.comp (artinSchreier K p) := by
  unfold unipShift
  rw [Polynomial.comp_assoc]
  change g.comp (unipShift (1 : K) (artinSchreier K p)) = g.comp (artinSchreier K p)
  rw [unipShift_one_artinSchreier]

lemma natDegree_comp_artinSchreier (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K]
    (g : Polynomial K) :
    (g.comp (artinSchreier K p)).natDegree = g.natDegree * p := by
  rw [Polynomial.natDegree_comp, artinSchreier_natDegree]

lemma comp_artinSchreier_injective (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K]
    {g₁ g₂ : Polynomial K} (h : g₁.comp (artinSchreier K p) = g₂.comp (artinSchreier K p)) :
    g₁ = g₂ := by
  have hsub : (g₁ - g₂).comp (artinSchreier K p) = 0 := by
    rw [Polynomial.sub_comp, h, sub_self]
  by_contra hne
  have hne0 : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : ((g₁ - g₂).comp (artinSchreier K p)).natDegree = (g₁ - g₂).natDegree * p :=
    natDegree_comp_artinSchreier p K (g₁ - g₂)
  by_cases hd0 : (g₁ - g₂).natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at hsub
    exact hne0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hsub])
  · have hpos : 0 < ((g₁ - g₂).comp (artinSchreier K p)).natDegree := by
      rw [hdeg]; exact Nat.mul_pos (Nat.pos_of_ne_zero hd0) hp.out.pos
    rw [hsub, Polynomial.natDegree_zero] at hpos
    exact Nat.lt_irrefl 0 hpos

lemma artinSchreier_eq_prod (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [CharP K p] :
    artinSchreier K p = ∏ a : ZMod p, (X - C (a.val : K)) := by
  let P : Polynomial K := ∏ a : ZMod p, (X - C (a.val : K))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)]
    simp [ZMod.card]
  have hA_monic := artinSchreier_monic p K
  have hA_deg := artinSchreier_natDegree p K
  -- Every (a.val : K) is a root of artinSchreier K p
  have hroot : ∀ a : ZMod p, (artinSchreier K p).IsRoot (a.val : K) := by
    intro a
    rw [Polynomial.IsRoot, artinSchreier, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : ∀ n : ℕ, (n : K) ^ p = (n : K) := by
      intro n
      induction n with
      | zero => simp [hp.out.ne_zero]
      | succ n ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
    rw [hpow a.val, sub_self]
  -- The elements (a.val : K) are pairwise distinct for a : ZMod p
  have hinj : Function.Injective (fun a : ZMod p => (a.val : K)) := by
    intro a b hab
    have hmod : a.val % p = b.val % p := by
      have hsub : ((a.val : K) - (b.val : K)) = 0 := sub_eq_zero.mpr hab
      by_cases hle : a.val ≤ b.val
      · have : ((b.val - a.val : ℕ) : K) = 0 := by rw [Nat.cast_sub hle, sub_eq_zero]; exact hab.symm
        have hdvd : p ∣ (b.val - a.val) := (CharP.cast_eq_zero_iff K p _).mp this
        have hlt : b.val - a.val < p := by have := b.val_lt; omega
        have h0 : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        have : a.val = b.val := by omega
        rw [this]
      · have hle' : b.val ≤ a.val := by omega
        have : ((a.val - b.val : ℕ) : K) = 0 := by rw [Nat.cast_sub hle', sub_eq_zero]; exact hab
        have hdvd : p ∣ (a.val - b.val) := (CharP.cast_eq_zero_iff K p _).mp this
        have hlt : a.val - b.val < p := by have := a.val_lt; omega
        have h0 : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        have : a.val = b.val := by omega
        rw [this]
    have ha : a.val % p = a.val := Nat.mod_eq_of_lt a.val_lt
    have hb : b.val % p = b.val := Nat.mod_eq_of_lt b.val_lt
    exact ZMod.val_injective p (by omega)
  -- Therefore P ∣ artinSchreier K p
  have hdvd : P ∣ artinSchreier K p := by
    refine Finset.prod_dvd_of_coprime ?_ (fun a _ => Polynomial.dvd_iff_isRoot.mpr (hroot a))
    intro a _ b _ hab
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hab (hinj h))))
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := fun h0 => artinSchreier_ne_zero p K (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hq
    rw [hA_deg, Polynomial.natDegree_mul hP_monic.ne_zero hq_ne, hP_deg] at this
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [hA_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at this
    exact this.symm
  have hq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hcoeff : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
    rw [hcoeff, map_one]
  rw [hq, hq1, mul_one]

theorem part2_artinSchreier (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (k : ℕ) (f : Polynomial K) :
    (f.natDegree ≤ k ∧ IsUnipInvariant p f) ↔
    ∃! g : Polynomial K, g.natDegree ≤ k / p ∧ f = g.comp (artinSchreier K p) := by
  constructor
  · rintro ⟨hdeg, hinv⟩
    have h1 : unipShift (1 : K) f = f := (isUnipInvariant_iff p f).mp hinv
    -- Prove existence by strong induction on f.natDegree
    have hex : ∀ (n : ℕ) (h : Polynomial K), h.natDegree ≤ n → unipShift (1 : K) h = h →
        ∃ g : Polynomial K, g.natDegree ≤ h.natDegree / p ∧ h = g.comp (artinSchreier K p) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro h hdeg_h h1_h
        by_cases h0 : h = 0
        · subst h0; exact ⟨0, by simp, by simp⟩
        · let c0 : K := h.eval 0
          let h' : Polynomial K := h - C c0
          have h1_h' : unipShift (1 : K) h' = h' := by
            unfold unipShift h'
            rw [Polynomial.sub_comp, Polynomial.C_comp]
            exact congrArg (· - C c0) h1_h
          have heval_h' : ∀ a : ZMod p, h'.eval (a.val : K) = 0 := by
            intro a
            have hinv_a : unipShift (a.val : K) h' = h' :=
              (isUnipInvariant_iff p h').mpr h1_h' a
            have hev := congrArg (Polynomial.eval 0) hinv_a
            unfold unipShift at hev
            rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
                zero_add] at hev
            rw [hev]
            simp [h', c0]
          -- Since h' vanishes at all (a.val : K), artinSchreier K p ∣ h'
          have hdvd : artinSchreier K p ∣ h' := by
            rw [artinSchreier_eq_prod p K]
            refine Finset.prod_dvd_of_coprime ?_ (fun a _ => Polynomial.dvd_iff_isRoot.mpr (heval_h' a))
            intro a _ b _ hab
            have hinj : (a.val : K) ≠ (b.val : K) := by
              intro heq
              apply hab
              have hmod : a.val = b.val := by
                by_cases hle : a.val ≤ b.val
                · have : ((b.val - a.val : ℕ) : K) = 0 := by rw [Nat.cast_sub hle, sub_eq_zero]; exact heq.symm
                  have hd : p ∣ (b.val - a.val) := (CharP.cast_eq_zero_iff K p _).mp this
                  have hlt : b.val - a.val < p := by have := b.val_lt; omega
                  have := Nat.eq_zero_of_dvd_of_lt hd hlt; omega
                · have hle' : b.val ≤ a.val := by omega
                  have : ((a.val - b.val : ℕ) : K) = 0 := by rw [Nat.cast_sub hle', sub_eq_zero]; exact heq
                  have hd : p ∣ (a.val - b.val) := (CharP.cast_eq_zero_iff K p _).mp this
                  have hlt : a.val - b.val < p := by have := a.val_lt; omega
                  have := Nat.eq_zero_of_dvd_of_lt hd hlt; omega
              exact ZMod.val_injective p hmod
            exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hinj))
          rcases hdvd with ⟨q, hq⟩
          by_cases hq0 : q = 0
          · subst hq0
            rw [mul_zero] at hq
            have heq : h = C c0 := sub_eq_zero.mp hq
            refine ⟨C c0, by simp, ?_⟩
            rw [Polynomial.C_comp, heq]
          · -- q ≠ 0: unipShift 1 q = q and q.natDegree + p = h'.natDegree ≤ h.natDegree
            have h1_q : unipShift (1 : K) q = q := by
              have hmul : artinSchreier K p * unipShift (1 : K) q = artinSchreier K p * q := by
                calc artinSchreier K p * unipShift (1 : K) q
                    = unipShift (1 : K) (artinSchreier K p) * unipShift (1 : K) q := by
                        rw [unipShift_one_artinSchreier]
                  _ = unipShift (1 : K) (artinSchreier K p * q) := by
                        unfold unipShift; rw [Polynomial.mul_comp]
                  _ = unipShift (1 : K) h' := by rw [← hq]
                  _ = h' := h1_h'
                  _ = artinSchreier K p * q := hq
              exact mul_left_cancel₀ (artinSchreier_ne_zero p K) hmul
            have hdeg_h' : h'.natDegree ≤ h.natDegree := by
              refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
              simp
            have hdeg_q : q.natDegree + p ≤ h.natDegree := by
              have := congrArg Polynomial.natDegree hq
              rw [Polynomial.natDegree_mul (artinSchreier_ne_zero p K) hq0,
                  artinSchreier_natDegree] at this
              omega
            have hq_lt : q.natDegree < n := by have := hp.out.pos; omega
            rcases ih q.natDegree hq_lt q (le_refl _) h1_q with ⟨g₁, hg₁_deg, hg₁_eq⟩
            refine ⟨C c0 + X * g₁, ?_, ?_⟩
            · have hdeg_Xg₁ : (X * g₁).natDegree ≤ g₁.natDegree + 1 := by
                refine le_trans (Polynomial.natDegree_mul_le) ?_
                simp [add_comm]
              have hdiv : q.natDegree / p + 1 ≤ h.natDegree / p := by
                have := Nat.div_le_div_right (c := p) hdeg_q
                rw [Nat.add_div_right _ hp.out.pos] at this
                exact this
              refine le_trans (Polynomial.natDegree_add_le _ _) ?_
              simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
              omega
            · rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
                  ← hg₁_eq, ← hq]
              dsimp only [h']; ring
    rcases hex f.natDegree f (le_refl _) h1 with ⟨g, hg_deg, hg_eq⟩
    refine ⟨g, ⟨le_trans hg_deg (Nat.div_le_div_right hdeg), hg_eq⟩, ?_⟩
    intro g' ⟨_, hg'_eq⟩
    exact comp_artinSchreier_injective p K (hg'_eq.symm.trans hg_eq)
  · rintro ⟨g, ⟨hg_deg, rfl⟩, _⟩
    refine ⟨?_, ?_⟩
    · rw [natDegree_comp_artinSchreier]
      exact le_trans (Nat.mul_le_mul_right p hg_deg) (Nat.div_mul_le_self k p)
    · rw [isUnipInvariant_iff]
      exact unipShift_comp_artinSchreier p K g

/-! ### Part 3: Exact K-basis, Große-Klönne and Breuil regimes -/

lemma sum_C_mul_pow_eq_comp {K : Type*} [CommRing K] {m : ℕ} (c : Fin m → K) (θ : Polynomial K) :
    (∑ j : Fin m, C (c j) * θ ^ j.val) = (∑ j : Fin m, C (c j) * X ^ j.val).comp θ := by
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]

lemma coeff_sum_C_mul_X_pow {K : Type*} [CommRing K] {m : ℕ} (c : Fin m → K) (j : Fin m) :
    (∑ i : Fin m, C (c i) * X ^ i.val).coeff j.val = c j := by
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem part3_basis (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p] (k : ℕ) :
    (∀ c : Fin (k / p + 1) → K,
      (∑ j : Fin (k / p + 1), C (c j) * (artinSchreier K p) ^ j.val) = 0 →
      ∀ j, c j = 0) ∧
    (∀ f : Polynomial K, f.natDegree ≤ k → IsUnipInvariant p f →
      ∃! c : Fin (k / p + 1) → K,
        f = ∑ j : Fin (k / p + 1), C (c j) * (artinSchreier K p) ^ j.val) ∧
    (k < p → ∀ f : Polynomial K, f.natDegree ≤ k → IsUnipInvariant p f →
      ∃ c : K, f = C c) ∧
    (p ≤ k → k < 2 * p →
      ((artinSchreier K p).natDegree ≤ k ∧ IsUnipInvariant p (artinSchreier K p) ∧
        ∀ c : K, artinSchreier K p ≠ C c) ∧
      (∀ f : Polynomial K, f.natDegree ≤ k → IsUnipInvariant p f →
        ∃! ab : K × K, f = C ab.1 + C ab.2 * artinSchreier K p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc j
    rw [sum_C_mul_pow_eq_comp] at hc
    have h0 : (∑ i : Fin (k / p + 1), C (c i) * X ^ i.val) = 0 :=
      comp_artinSchreier_injective p K (by simpa using hc)
    have hcoeff := congrArg (fun q => q.coeff j.val) h0
    rw [coeff_sum_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
    exact hcoeff
  · intro f hdeg hinv
    rcases (part2_artinSchreier p K k f).mp ⟨hdeg, hinv⟩ with ⟨g, ⟨hg_deg, rfl⟩, _⟩
    let c : Fin (k / p + 1) → K := fun j => g.coeff j.val
    have hg_eq : g = ∑ j : Fin (k / p + 1), C (c j) * X ^ j.val := by
      ext n
      by_cases hn : n < k / p + 1
      · exact (coeff_sum_C_mul_X_pow c ⟨n, hn⟩).symm
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        rw [Polynomial.finsetSum_coeff]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        simp [show n ≠ j.val by omega]
    refine ⟨c, ?_, ?_⟩
    · dsimp only
      rw [sum_C_mul_pow_eq_comp, ← hg_eq]
    · intro c' hc'
      rw [sum_C_mul_pow_eq_comp] at hc'
      have hgeq : (∑ j : Fin (k / p + 1), C (c' j) * X ^ j.val) = g :=
        comp_artinSchreier_injective p K hc'.symm
      funext j
      have hcoeff := congrArg (fun q => q.coeff j.val) hgeq
      rw [coeff_sum_C_mul_X_pow] at hcoeff
      exact hcoeff
  · intro hkp f hdeg hinv
    rcases (part2_artinSchreier p K k f).mp ⟨hdeg, hinv⟩ with ⟨g, ⟨hg_deg, rfl⟩, _⟩
    have hdiv0 : k / p = 0 := Nat.div_eq_of_lt hkp
    have hd0 : g.natDegree = 0 := by omega
    refine ⟨g.coeff 0, ?_⟩
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    rw [Polynomial.C_comp]
  · intro hpk hk2p
    have hdiv1 : k / p = 1 := by
      have h1 : 1 ≤ k / p := (Nat.le_div_iff_mul_le hp.out.pos).mpr (by omega)
      have h2 : k / p < 2 := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (by omega)
      omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [artinSchreier_natDegree]; exact hpk
    · rw [isUnipInvariant_iff]; exact unipShift_one_artinSchreier p K
    · intro c hc
      have := congrArg Polynomial.natDegree hc
      rw [artinSchreier_natDegree, Polynomial.natDegree_C] at this
      exact hp.out.ne_zero this
    · intro f hdeg hinv
      rcases (part2_artinSchreier p K k f).mp ⟨hdeg, hinv⟩ with ⟨g, ⟨hg_deg, rfl⟩, _⟩
      have hd1 : g.natDegree ≤ 1 := by omega
      have hg_eq : g = C (g.coeff 0) + C (g.coeff 1) * X := by
        ext n
        cases n with
        | zero => simp
        | succ n' =>
          cases n' with
          | zero => simp
          | succ n'' =>
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp
      refine ⟨(g.coeff 0, g.coeff 1), ?_, ?_⟩
      · dsimp only
        conv_lhs => rw [hg_eq]
        rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      · rintro ⟨a, b⟩ hab
        have hcomp : (C a + C b * X).comp (artinSchreier K p) = g.comp (artinSchreier K p) := by
          rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
          exact hab.symm
        have hgeq : C a + C b * X = g := comp_artinSchreier_injective p K hcomp
        have h0 := congrArg (fun q => q.coeff 0) hgeq
        have h1 := congrArg (fun q => q.coeff 1) hgeq
        simp at h0 h1
        exact Prod.ext h0 h1

/-! ### Part 4: Integral `SL_2(ℤ)`-stability and dehomogenization intertwining -/

lemma evalHomog_add {R : Type*} [CommRing R] {k : ℕ} (c₁ c₂ : Fin (k + 1) → R) (x y : R) :
    evalHomog (fun i => c₁ i + c₂ i) x y = evalHomog c₁ x y + evalHomog c₂ x y := by
  unfold evalHomog
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma evalHomog_smul {R : Type*} [CommRing R] {k : ℕ} (r : R) (c : Fin (k + 1) → R) (x y : R) :
    evalHomog (fun i => r * c i) x y = r * evalHomog c x y := by
  unfold evalHomog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma evalHomog_mul_linear {k : ℕ} (c : Fin (k + 1) → ℤ) (α β : ℤ) :
    ∃ c' : Fin (k + 2) → ℤ,
      ∀ x y : ℤ, evalHomog c' x y = (α * x + β * y) * evalHomog c x y := by
  let c' : Fin (k + 2) → ℤ := fun j =>
    (if h : j.val < k + 1 then α * c ⟨j.val, h⟩ else 0) +
    (if h : 0 < j.val then β * c ⟨j.val - 1, by omega⟩ else 0)
  refine ⟨c', fun x y => ?_⟩
  unfold evalHomog
  have hsplit : ∑ j : Fin (k + 2), c' j * x ^ (k + 1 - j.val) * y ^ j.val =
      (∑ j : Fin (k + 2), (if h : j.val < k + 1 then α * c ⟨j.val, h⟩ else 0) *
        x ^ (k + 1 - j.val) * y ^ j.val) +
      (∑ j : Fin (k + 2), (if h : 0 < j.val then β * c ⟨j.val - 1, by omega⟩ else 0) *
        x ^ (k + 1 - j.val) * y ^ j.val) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [c']; ring
  rw [hsplit, add_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    have hlast : (if h : (Fin.last (k + 1)).val < k + 1 then α * c ⟨_, h⟩ else 0) *
        x ^ (k + 1 - (Fin.last (k + 1)).val) * y ^ (Fin.last (k + 1)).val = 0 := by simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
    have hexp : k + 1 - i.val = (k - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  · rw [Fin.sum_univ_succ]
    have hfirst : (if h : 0 < (0 : Fin (k + 2)).val then β * c ⟨(0 : Fin (k + 2)).val - 1, by omega⟩ else 0) *
        x ^ (k + 1 - (0 : Fin (k + 2)).val) * y ^ (0 : Fin (k + 2)).val = 0 := by simp
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    have hexp : k + 1 - (i.val + 1) = k - i.val := by omega
    rw [hexp, pow_succ]
    ring

lemma evalHomog_pow_linear (m n : ℕ) (a d b e : ℤ) :
    ∃ c : Fin (m + n + 1) → ℤ,
      ∀ x y : ℤ, evalHomog c x y = (a * x + d * y) ^ m * (b * x + e * y) ^ n := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero =>
      refine ⟨fun _ => 1, fun x y => ?_⟩
      simp [evalHomog]
    | succ n ih =>
      rcases ih with ⟨c, hc⟩
      rcases evalHomog_mul_linear c b e with ⟨c', hc'⟩
      refine ⟨c', fun x y => ?_⟩
      rw [hc' x y, hc x y]
      simp [pow_succ]; ring
  | succ m ih =>
    rcases ih n with ⟨c, hc⟩
    rcases evalHomog_mul_linear c a d with ⟨c', hc'⟩
    refine ⟨fun i => c' ⟨i.val, by omega⟩, fun x y => ?_⟩
    have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (f : Fin (k₂ + 1) → ℤ),
        evalHomog (fun i : Fin (k₁ + 1) => f ⟨i.val, by omega⟩) x y = evalHomog f x y := by
      intro k₁ k₂ hk f; subst hk; rfl
    rw [hcast (m + 1 + n) (m + n + 1) (by omega) c', hc' x y, hc x y, pow_succ]
    ring

theorem part4_sl2_stability (k : ℕ) (c : Fin (k + 1) → ℤ) (a b d e : ℤ) :
    ∃ c' : Fin (k + 1) → ℤ,
      ∀ x y : ℤ, evalHomog c' x y = evalHomog c (a * x + d * y) (b * x + e * y) := by
  have hterm : ∀ i : Fin (k + 1), ∃ ci : Fin (k + 1) → ℤ,
      ∀ x y : ℤ, evalHomog ci x y = c i * (a * x + d * y) ^ (k - i.val) * (b * x + e * y) ^ i.val := by
    intro i
    rcases evalHomog_pow_linear (k - i.val) i.val a d b e with ⟨ci, hci⟩
    have hk : k - i.val + i.val = k := Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)
    refine ⟨fun j => c i * ci ⟨j.val, by omega⟩, fun x y => ?_⟩
    rw [evalHomog_smul]
    have hcast : ∀ (k₁ k₂ : ℕ) (h : k₁ = k₂) (f : Fin (k₂ + 1) → ℤ),
        evalHomog (fun j : Fin (k₁ + 1) => f ⟨j.val, by omega⟩) x y = evalHomog f x y := by
      intro k₁ k₂ h f; subst h; rfl
    rw [hcast k (k - i.val + i.val) hk.symm ci, hci x y]
    ring
  choose cf hcf using hterm
  refine ⟨fun j => ∑ i : Fin (k + 1), cf i j, fun x y => ?_⟩
  unfold evalHomog
  calc ∑ j : Fin (k + 1), (∑ i : Fin (k + 1), cf i j) * x ^ (k - j.val) * y ^ j.val
      = ∑ j : Fin (k + 1), ∑ i : Fin (k + 1), cf i j * x ^ (k - j.val) * y ^ j.val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), cf i j * x ^ (k - j.val) * y ^ j.val :=
          Finset.sum_comm
    _ = ∑ i : Fin (k + 1), c i * (a * x + d * y) ^ (k - i.val) * (b * x + e * y) ^ i.val :=
          Finset.sum_congr rfl fun i _ => hcf i x y

theorem part4_dehomog (R : Type) [CommRing R] (k : ℕ) (c : Fin (k + 1) → R) (m : R) (t : R) :
    evalHomog c 1 (m + t) = (unipShift m (dehomog c)).eval t := by
  unfold evalHomog unipShift dehomog
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, add_comm]

/-! ### Part 5: Mod-`p²` lift obstruction -/

theorem part5_mod_p2 (p : ℕ) [hp : Fact p.Prime] :
    (unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) -
      artinSchreier (ZMod (p ^ 2)) p).coeff 1 = (p : ZMod (p ^ 2)) ∧
    unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) ≠
      artinSchreier (ZMod (p ^ 2)) p := by
  have hcoeff : (unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) -
      artinSchreier (ZMod (p ^ 2)) p).coeff 1 = (p : ZMod (p ^ 2)) := by
    have hdiff : unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) -
        artinSchreier (ZMod (p ^ 2)) p =
        (X + 1 : Polynomial (ZMod (p ^ 2))) ^ p - X ^ p - 1 := by
      unfold unipShift artinSchreier
      rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, map_one]
      ring
    rw [hdiff, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        if_neg (hp.out.one_lt.ne), Polynomial.coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0),
        sub_zero, sub_zero]
    rw [add_pow]
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right]
    · intro k _ hk
      simp [Polynomial.coeff_X_pow, hk.symm]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_lt hp.out.one_lt)) h
  refine ⟨hcoeff, ?_⟩
  intro heq
  have h0 := congrArg (fun q => q.coeff 1) (sub_eq_zero.mpr heq)
  rw [hcoeff, Polynomial.coeff_zero] at h0
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h0
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.out.pos hdvd
  have hgt : p < p ^ 2 := by
    have := hp.out.one_lt
    nlinarith
  omega

end OMA.P_mo_232814

theorem OMA.solution : type_of% @OMA.S_mo_232814.main :=
  ⟨fun p _ _K _ _ =>
    ⟨OMA.P_mo_232814.unipShift_zero,
     OMA.P_mo_232814.unipShift_comp,
     OMA.P_mo_232814.unipShift_natDegree_le,
     OMA.P_mo_232814.isUnipInvariant_iff p⟩,
   fun p _ K _ _ k f => OMA.P_mo_232814.part2_artinSchreier p K k f,
   fun p _ K _ _ k => OMA.P_mo_232814.part3_basis p K k,
   OMA.P_mo_232814.part4_sl2_stability,
   OMA.P_mo_232814.part4_dehomog,
   fun p _ => OMA.P_mo_232814.part5_mod_p2 p⟩
