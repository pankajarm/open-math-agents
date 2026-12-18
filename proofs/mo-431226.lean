import OMAStatements.S_mo_431226

open OMA.S_mo_431226

namespace OMA_mo_431226

private lemma neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero
  rw [A.zero_add] at h
  exact h

private lemma neg_add_cancel (A : AbGroup) (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private lemma neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h1 : A.add (A.neg (A.neg a)) (A.neg a) = A.zero := neg_add_cancel A (A.neg a)
  have h2 := congrArg (fun x => A.add x a) h1
  rw [A.add_assoc, neg_add_cancel, A.add_zero, A.zero_add] at h2
  exact h2

private lemma sub_eq_zero_iff (A : AbGroup) (a b : A.Carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => A.add x b) h
    rw [A.add_assoc, neg_add_cancel, A.add_zero, A.zero_add] at h1
    exact h1
  · intro h; subst h; exact A.add_neg a

private lemma nsmul_zero (A : AbGroup) (k : Nat) : nsmul A k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nsmul, ih, A.add_zero]

private lemma part2 (A : AbGroup) (k : Nat) (a : Nat → A.Carrier)
    (h : ∀ m, telescopeMap A k a m = A.zero) : ∀ m, a m = A.zero := by
  intro m
  induction m with
  | zero => exact h 0
  | succ m ih =>
    have hm := h (m + 1)
    simp only [telescopeMap] at hm
    rw [ih, nsmul_zero, neg_zero, A.add_zero] at hm
    exact hm

private def cDown (A : AbGroup) (divK : A.Carrier → A.Carrier) (f : Nat → A.Carrier) (N : Nat) :
    Nat → A.Carrier
  | 0 => A.zero
  | d + 1 => divK (A.add (cDown A divK f N d) (A.neg (f (N - d))))

private lemma part5 (A : AbGroup) (k : Nat) (divK : A.Carrier → A.Carrier)
    (hR : ∀ a, nsmul A k (divK a) = a) (hL : ∀ a, divK (nsmul A k a) = a) :
    (∀ a : A.Carrier, EqModTelescope A k (singleZero A a) (fun _ => A.zero) → a = A.zero) ∧
    (∀ f : Nat → A.Carrier, FinSupp A f →
      ∃ a : A.Carrier, EqModTelescope A k f (singleZero A a)) := by
  have hdiv0 : divK A.zero = A.zero := by
    calc divK A.zero = divK (nsmul A k A.zero) := by rw [nsmul_zero]
      _ = A.zero := hL A.zero
  constructor
  · rintro a ⟨c, ⟨N, hN⟩, hc⟩
    have hc_zero : ∀ d : Nat, d ≤ N → c (N - d) = A.zero := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero]
        exact hN N (Nat.le_refl N)
      | succ d ih =>
        intro hd
        have hstep := hc (N - d)
        have hpos : 1 ≤ N - d := by omega
        have hsub : N - d = (N - (d + 1)) + 1 := by omega
        rw [hsub] at hstep
        simp only [singleZero, A.zero_add, telescopeMap] at hstep
        rw [← hsub, ih (by omega)] at hstep
        have h1 : A.zero = A.neg (nsmul A k (c (N - (d + 1)))) := by
          rw [A.zero_add] at hstep; exact hstep
        have h2 : nsmul A k (c (N - (d + 1))) = A.zero := by
          have := congrArg A.neg h1
          rw [neg_zero, neg_neg] at this
          exact this.symm
        have h3 := congrArg divK h2
        rw [hL, hdiv0] at h3
        exact h3
    have hc0 : c 0 = A.zero := by
      have := hc_zero N (Nat.le_refl N)
      rwa [Nat.sub_self] at this
    have ha := hc 0
    simp only [singleZero, A.zero_add, telescopeMap, hc0] at ha
    exact ha
  · rintro f ⟨N, hN⟩
    let c : Nat → A.Carrier := fun m =>
      if N ≤ m then A.zero else cDown A divK f N (N - m)
    refine ⟨A.add (f 0) (A.neg (c 0)), c, ⟨N, fun m hm => by simp [c, hm]⟩, fun m => ?_⟩
    cases m with
    | zero =>
      simp only [singleZero, telescopeMap]
      rw [A.add_assoc, neg_add_cancel, A.add_zero]
    | succ m =>
      simp only [singleZero, A.zero_add, telescopeMap]
      by_cases hge : N ≤ m + 1
      · have hfm : f (m + 1) = A.zero := hN (m + 1) hge
        by_cases hmge : N ≤ m
        · simp only [c, hge, hmge, ↓reduceIte, nsmul_zero, neg_zero, A.add_zero, hfm]
        · have hmN : N = m + 1 := by omega
          have hsub : N - m = 1 := by omega
          dsimp only [c]
          rw [if_pos hge, if_neg hmge, hsub]
          simp only [cDown, Nat.sub_zero, hR, A.zero_add, neg_neg]
          rw [hmN, hfm]
      · have hmge : ¬ N ≤ m := by omega
        have hsub : N - m = (N - (m + 1)) + 1 := by omega
        have hidx : N - (N - (m + 1)) = m + 1 := by omega
        simp only [c, hge, hmge, ↓reduceIte, hsub, cDown, hidx, hR]
        -- Goal: f (m + 1) = cDown ... + neg (cDown ... + neg (f (m + 1)))
        have hneg_add : ∀ x y : A.Carrier, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
          intro x y
          have h0 : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
            rw [A.add_assoc, ← A.add_assoc y (A.neg x), A.add_comm y (A.neg x),
              A.add_assoc (A.neg x), A.add_neg, A.add_zero, A.add_neg]
          have h1 := congrArg (fun z => A.add (A.neg (A.add x y)) z) h0
          rw [← A.add_assoc, neg_add_cancel, A.zero_add, A.add_zero] at h1
          exact h1.symm
        rw [hneg_add, neg_neg, ← A.add_assoc, A.add_neg, A.zero_add]

private lemma eq_rec_zero_iff {A B : AbGroup} (h : A = B) (x : A.Carrier) :
    (h ▸ x : B.Carrier) = B.zero ↔ x = A.zero := by
  cases h; rfl

end OMA_mo_431226

theorem OMA.solution : type_of% @OMA.S_mo_431226.main := by
  refine ⟨?_, OMA_mo_431226.part2, ?_, ?_, OMA_mo_431226.part5⟩
  · intro L H n
    exact ⟨L.exact_pi0 H n, L.exact_piM H n, fun w => (L.exact_pi1 H n w).symm⟩
  · intro L H n hinj
    refine ⟨fun z => ?_, L.exact_pi0 H n⟩
    have hphi0 : (L.phi H (n - 1)).toFun ((L.bdry H n).toFun z) = (L.pi0 H (n - 1)).zero :=
      (L.exact_pi1 H n ((L.bdry H n).toFun z)).mpr ⟨z, rfl⟩
    have hbdry0 := hinj ((L.bdry H n).toFun z) hphi0
    exact (L.exact_piM H n z).mp hbdry0
  · intro L H n k h1 h2 hphi1 hphi2
    constructor
    · intro x
      rw [L.exact_pi0 H n]
      constructor
      · rintro ⟨y, hy⟩; exact ⟨y, by rw [← hphi1, hy]⟩
      · rintro ⟨y, hy⟩; exact ⟨y, by rw [hphi1, hy]⟩
    · intro w
      rw [← L.exact_pi1 H n, hphi2]
      exact OMA_mo_431226.eq_rec_zero_iff h2 (nsmul (L.pi1 H (n - 1)) k w)
