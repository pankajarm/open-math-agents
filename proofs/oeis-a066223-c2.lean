import OMAStatements.S_oeis_a066223_c2

/-!
Proof of `OMA.S_oeis_a066223_c2.main` (OEIS A066223).

Credits:
- Part (i) adapts the proof of `OMA.S_oeis_a066223.main` first solved by @justusklocke-cloud
  (PR #29177) and shortened on main by @vubui (PR #38200).
- Parts (ii) and (iii) (explicit bijection for the involution recurrence on `Equiv.Perm (Fin n)`,
  bridge `(involutionCount n : ℤ) = t n`, and Mathar's recurrence for `aInv`): @pankajarm.
-/

namespace OMA.S_oeis_a066223_c2.Proof

open OMA.S_oeis_a066223_c2 Classical

private abbrev Inv (m : ℕ) := {σ : Equiv.Perm (Fin m) // σ * σ = 1}

/-! ### Section 1: Extending and restricting permutations that fix the last element -/

private def extendFixed {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun i => (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i => (τ.symm i).castSucc)
  left_inv x := by
    refine Fin.lastCases ?_ (fun i => ?_) x <;> simp
  right_inv x := by
    refine Fin.lastCases ?_ (fun i => ?_) x <;> simp

private lemma extendFixed_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    extendFixed τ (Fin.last m) = Fin.last m := by
  simp [extendFixed]

private lemma extendFixed_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    extendFixed τ i.castSucc = (τ i).castSucc := by
  simp [extendFixed]

private lemma extendFixed_one {m : ℕ} :
    extendFixed (1 : Equiv.Perm (Fin m)) = 1 := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [extendFixed_last]
  · simp [extendFixed_castSucc]

private lemma extendFixed_mul {m : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    extendFixed (τ₁ * τ₂) = extendFixed τ₁ * extendFixed τ₂ := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [Equiv.Perm.mul_apply, extendFixed_last]
  · simp [Equiv.Perm.mul_apply, extendFixed_castSucc]

private lemma extendFixed_injective {m : ℕ} :
    Function.Injective (@extendFixed m) := by
  intro τ₁ τ₂ h
  ext i
  have hi := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ i.castSucc) h
  rw [extendFixed_castSucc, extendFixed_castSucc] at hi
  exact congrArg Fin.val (Fin.castSucc_injective m hi)

private lemma symm_fix_of_fix {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    (hfix : σ (Fin.last m) = Fin.last m) :
    σ.symm (Fin.last m) = Fin.last m := by
  rw [Equiv.symm_apply_eq]
  exact hfix.symm

private def restrictFixed {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hfix : σ (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) where
  toFun i := Fin.castPred (σ i.castSucc) fun h =>
    Fin.castSucc_ne_last i (σ.injective (h.trans hfix.symm))
  invFun i := Fin.castPred (σ.symm i.castSucc) fun h =>
    Fin.castSucc_ne_last i (σ.symm.injective (h.trans (symm_fix_of_fix hfix).symm))
  left_inv i := by
    apply Fin.castSucc_injective
    simp only [Fin.castSucc_castPred, Equiv.symm_apply_apply]
  right_inv i := by
    apply Fin.castSucc_injective
    simp only [Fin.castSucc_castPred, Equiv.apply_symm_apply]

private lemma extendFixed_restrictFixed {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hfix : σ (Fin.last m) = Fin.last m) :
    extendFixed (restrictFixed σ hfix) = σ := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · rw [extendFixed_last, hfix]
  · simp [extendFixed_castSucc, restrictFixed]

private lemma restrictFixed_extendFixed {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    restrictFixed (extendFixed τ) (extendFixed_last τ) = τ :=
  extendFixed_injective (extendFixed_restrictFixed (extendFixed τ) (extendFixed_last τ))

private lemma restrictFixed_involution {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    (hinv : σ * σ = 1) (hfix : σ (Fin.last m) = Fin.last m) :
    restrictFixed σ hfix * restrictFixed σ hfix = 1 := by
  apply extendFixed_injective
  rw [extendFixed_mul, extendFixed_restrictFixed, extendFixed_one, hinv]

/-! ### Section 2: Bijection `Inv (n + 2) ≃ Inv (n + 1) ⊕ (Fin (n + 1) × Inv n)` -/

private def swapLast (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))

private def swapInto (n : ℕ) (j : Fin (n + 1)) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap j.castSucc (Fin.last n).castSucc

private lemma swapInto_last (n : ℕ) (j : Fin (n + 1)) :
    swapInto n j (Fin.last (n + 1)) = Fin.last (n + 1) := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact (Fin.castSucc_ne_last j).symm
  · exact (Fin.castSucc_ne_last (Fin.last n)).symm

private lemma swapLast_mul_self (n : ℕ) : swapLast n * swapLast n = 1 :=
  Equiv.swap_mul_self _ _

private lemma swapInto_mul_self (n : ℕ) (j : Fin (n + 1)) : swapInto n j * swapInto n j = 1 :=
  Equiv.swap_mul_self _ _

private lemma extendFixed2_involution {n : ℕ} (j : Fin (n + 1)) (τ : Inv n) :
    let σ := swapInto n j * (swapLast n * extendFixed (extendFixed τ.1)) * swapInto n j
    σ * σ = 1 := by
  intro σ
  set E : Equiv.Perm (Fin (n + 2)) := extendFixed (extendFixed τ.1)
  have hE_inv : E * E = 1 := by
    rw [← extendFixed_mul, ← extendFixed_mul, τ.2, extendFixed_one, extendFixed_one]
  have hE_last : E (Fin.last (n + 1)) = Fin.last (n + 1) := extendFixed_last _
  have hE_penult : E (Fin.last n).castSucc = (Fin.last n).castSucc := by
    rw [extendFixed_castSucc, extendFixed_last]
  have hcomm : swapLast n * E = E * swapLast n := by
    ext x
    simp only [Equiv.Perm.mul_apply]
    refine Fin.lastCases ?_ (fun y => ?_) x
    · rw [hE_last, swapLast, Equiv.swap_apply_right, hE_penult]
    · refine Fin.lastCases ?_ (fun k => ?_) y
      · rw [hE_penult, swapLast, Equiv.swap_apply_left, hE_last]
      · have hne1 : k.castSucc.castSucc ≠ (Fin.last n).castSucc := fun h =>
          Fin.castSucc_ne_last k (Fin.castSucc_injective _ h)
        have hne2 : k.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
        have hEk : E k.castSucc.castSucc = (τ.1 k).castSucc.castSucc := by
          rw [extendFixed_castSucc, extendFixed_castSucc]
        have hne1' : (τ.1 k).castSucc.castSucc ≠ (Fin.last n).castSucc := fun h =>
          Fin.castSucc_ne_last (τ.1 k) (Fin.castSucc_injective _ h)
        have hne2' : (τ.1 k).castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
        rw [swapLast, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hEk,
          Equiv.swap_apply_of_ne_of_ne hne1' hne2']
  have hmid : (swapLast n * E) * (swapLast n * E) = 1 := by
    calc (swapLast n * E) * (swapLast n * E)
        = swapLast n * (E * swapLast n) * E := by group
      _ = swapLast n * (swapLast n * E) * E := by rw [← hcomm]
      _ = (swapLast n * swapLast n) * (E * E) := by group
      _ = 1 := by rw [swapLast_mul_self, hE_inv, mul_one]
  have hσ_def : σ = swapInto n j * (swapLast n * E) * swapInto n j := rfl
  calc σ * σ
      = swapInto n j * (swapLast n * E) * (swapInto n j * swapInto n j) *
          (swapLast n * E) * swapInto n j := by rw [hσ_def]; group
    _ = swapInto n j * ((swapLast n * E) * (swapLast n * E)) * swapInto n j := by
        rw [swapInto_mul_self]; group
    _ = swapInto n j * swapInto n j := by rw [hmid, mul_one]
    _ = 1 := swapInto_mul_self n j

private lemma moved_decomp_props {n : ℕ} (σ : Inv (n + 2))
    (hne : σ.1 (Fin.last (n + 1)) ≠ Fin.last (n + 1)) :
    let j : Fin (n + 1) := Fin.castPred (σ.1 (Fin.last (n + 1))) hne
    let ρ : Equiv.Perm (Fin (n + 2)) := swapLast n * (swapInto n j * σ.1 * swapInto n j)
    ρ (Fin.last (n + 1)) = Fin.last (n + 1) ∧
      ρ (Fin.last n).castSucc = (Fin.last n).castSucc ∧
      ρ * ρ = 1 := by
  intro j ρ
  set σ' : Equiv.Perm (Fin (n + 2)) := swapInto n j * σ.1 * swapInto n j
  have hσ'_inv : σ' * σ' = 1 := by
    calc σ' * σ'
        = swapInto n j * σ.1 * (swapInto n j * swapInto n j) * σ.1 * swapInto n j := by
            simp only [σ']; group
      _ = swapInto n j * (σ.1 * σ.1) * swapInto n j := by rw [swapInto_mul_self]; group
      _ = 1 := by rw [σ.2, mul_one, swapInto_mul_self]
  have hσ'_last : σ' (Fin.last (n + 1)) = (Fin.last n).castSucc := by
    simp only [σ', Equiv.Perm.mul_apply, swapInto_last]
    have hj : σ.1 (Fin.last (n + 1)) = j.castSucc := by simp [j]
    rw [hj, swapInto, Equiv.swap_apply_left]
  have hσ'_penult : σ' (Fin.last n).castSucc = Fin.last (n + 1) := by
    have h := congrArg (fun f : Equiv.Perm (Fin (n + 2)) => f (Fin.last (n + 1))) hσ'_inv
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hσ'_last] at h
    exact h
  have hρ_last : ρ (Fin.last (n + 1)) = Fin.last (n + 1) := by
    change swapLast n (σ' (Fin.last (n + 1))) = Fin.last (n + 1)
    rw [hσ'_last, swapLast, Equiv.swap_apply_left]
  have hρ_penult : ρ (Fin.last n).castSucc = (Fin.last n).castSucc := by
    change swapLast n (σ' (Fin.last n).castSucc) = (Fin.last n).castSucc
    rw [hσ'_penult, swapLast, Equiv.swap_apply_right]
  refine ⟨hρ_last, hρ_penult, ?_⟩
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  refine Fin.lastCases ?_ (fun y => ?_) x
  · rw [hρ_last, hρ_last]
  · refine Fin.lastCases ?_ (fun k => ?_) y
    · rw [hρ_penult, hρ_penult]
    · have hne1 : σ' k.castSucc.castSucc ≠ (Fin.last n).castSucc := by
        intro h
        have := σ'.injective (h.trans hσ'_last.symm)
        exact Fin.castSucc_ne_last _ this
      have hne2 : σ' k.castSucc.castSucc ≠ Fin.last (n + 1) := by
        intro h
        have := σ'.injective (h.trans hσ'_penult.symm)
        exact Fin.castSucc_ne_last k (Fin.castSucc_injective _ this)
      have hρk : ρ k.castSucc.castSucc = σ' k.castSucc.castSucc := by
        change swapLast n (σ' k.castSucc.castSucc) = σ' k.castSucc.castSucc
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      have hσ'2 : σ' (σ' k.castSucc.castSucc) = k.castSucc.castSucc := by
        have h := congrArg (fun f : Equiv.Perm (Fin (n + 2)) => f k.castSucc.castSucc) hσ'_inv
        simpa [Equiv.Perm.mul_apply] using h
      have hkne1 : k.castSucc.castSucc ≠ (Fin.last n).castSucc := fun h =>
        Fin.castSucc_ne_last k (Fin.castSucc_injective _ h)
      have hkne2 : k.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
      have hρ2 : ρ (σ' k.castSucc.castSucc) = swapLast n (σ' (σ' k.castSucc.castSucc)) := rfl
      rw [hρk, hρ2, hσ'2, swapLast, Equiv.swap_apply_of_ne_of_ne hkne1 hkne2]

private noncomputable def invEquiv (n : ℕ) :
    Inv (n + 2) ≃ Inv (n + 1) ⊕ (Fin (n + 1) × Inv n) where
  toFun σ :=
    if h : σ.1 (Fin.last (n + 1)) = Fin.last (n + 1) then
      Sum.inl ⟨restrictFixed σ.1 h, restrictFixed_involution σ.2 h⟩
    else
      let j : Fin (n + 1) := Fin.castPred (σ.1 (Fin.last (n + 1))) h
      let ρ : Equiv.Perm (Fin (n + 2)) := swapLast n * (swapInto n j * σ.1 * swapInto n j)
      have hρ := moved_decomp_props σ h
      let ρ1 : Equiv.Perm (Fin (n + 1)) := restrictFixed ρ hρ.1
      have hρ1_fix : ρ1 (Fin.last n) = Fin.last n := by
        apply Fin.castSucc_injective
        rw [← extendFixed_castSucc, extendFixed_restrictFixed]
        exact hρ.2.1
      let τ : Equiv.Perm (Fin n) := restrictFixed ρ1 hρ1_fix
      have hτ_inv : τ * τ = 1 :=
        restrictFixed_involution (restrictFixed_involution hρ.2.2 hρ.1) hρ1_fix
      Sum.inr (j, ⟨τ, hτ_inv⟩)
  invFun s :=
    match s with
    | Sum.inl τ =>
        ⟨extendFixed τ.1, by rw [← extendFixed_mul, τ.2, extendFixed_one]⟩
    | Sum.inr (j, τ) =>
        ⟨swapInto n j * (swapLast n * extendFixed (extendFixed τ.1)) * swapInto n j,
          extendFixed2_involution j τ⟩
  left_inv σ := by
    by_cases h : σ.1 (Fin.last (n + 1)) = Fin.last (n + 1)
    · simp only [dif_pos h]
      apply Subtype.ext
      exact extendFixed_restrictFixed σ.1 h
    · simp only [dif_neg h]
      apply Subtype.ext
      set j : Fin (n + 1) := Fin.castPred (σ.1 (Fin.last (n + 1))) h
      set ρ : Equiv.Perm (Fin (n + 2)) := swapLast n * (swapInto n j * σ.1 * swapInto n j)
      have hρ := moved_decomp_props σ h
      have hE : extendFixed (extendFixed (restrictFixed (restrictFixed ρ hρ.1) (by
          apply Fin.castSucc_injective
          rw [← extendFixed_castSucc, extendFixed_restrictFixed]
          exact hρ.2.1))) = ρ := by
        rw [extendFixed_restrictFixed, extendFixed_restrictFixed]
      change swapInto n j * (swapLast n * _) * swapInto n j = σ.1
      rw [hE]
      calc swapInto n j * (swapLast n * (swapLast n * (swapInto n j * σ.1 * swapInto n j))) *
              swapInto n j
          = (swapInto n j * ((swapLast n * swapLast n) * swapInto n j)) * σ.1 *
              (swapInto n j * swapInto n j) := by group
        _ = σ.1 := by rw [swapLast_mul_self, one_mul, swapInto_mul_self, one_mul, mul_one]
  right_inv s := by
    rcases s with τ | ⟨j, τ⟩
    · have hfix : extendFixed τ.1 (Fin.last (n + 1)) = Fin.last (n + 1) := extendFixed_last τ.1
      simp only [dif_pos hfix]
      congr 1
      apply Subtype.ext
      exact restrictFixed_extendFixed τ.1
    · set E : Equiv.Perm (Fin (n + 2)) := extendFixed (extendFixed τ.1)
      set σVal : Equiv.Perm (Fin (n + 2)) := swapInto n j * (swapLast n * E) * swapInto n j
      have hσ_last : σVal (Fin.last (n + 1)) = j.castSucc := by
        simp only [σVal, Equiv.Perm.mul_apply, swapInto_last]
        have hEl : E (Fin.last (n + 1)) = Fin.last (n + 1) := extendFixed_last _
        rw [hEl, swapLast, Equiv.swap_apply_right, swapInto, Equiv.swap_apply_right]
      have hne : σVal (Fin.last (n + 1)) ≠ Fin.last (n + 1) := by
        rw [hσ_last]
        exact Fin.castSucc_ne_last j
      change (if h : σVal (Fin.last (n + 1)) = Fin.last (n + 1) then _ else _) = Sum.inr (j, τ)
      rw [dif_neg hne]
      have hj_eq : Fin.castPred (σVal (Fin.last (n + 1))) hne = j := by
        apply Fin.castSucc_injective
        rw [Fin.castSucc_castPred, hσ_last]
      refine congrArg Sum.inr (Prod.ext hj_eq ?_)
      apply Subtype.ext
      have hρ_eq : swapLast n * (swapInto n (Fin.castPred (σVal (Fin.last (n + 1))) hne) *
          σVal * swapInto n (Fin.castPred (σVal (Fin.last (n + 1))) hne)) = E := by
        rw [hj_eq]
        calc swapLast n * (swapInto n j * (swapInto n j * (swapLast n * E) * swapInto n j) *
                swapInto n j)
            = swapLast n * ((swapInto n j * swapInto n j) * (swapLast n * E) *
                (swapInto n j * swapInto n j)) := by group
          _ = (swapLast n * swapLast n) * E := by rw [swapInto_mul_self]; group
          _ = E := by rw [swapLast_mul_self, one_mul]
      apply extendFixed_injective
      apply extendFixed_injective
      dsimp only
      rw [extendFixed_restrictFixed, extendFixed_restrictFixed]
      exact hρ_eq

private lemma involutionCount_zero : involutionCount 0 = 1 := by
  rw [involutionCount, Fintype.card_eq_one_iff]
  refine ⟨⟨1, mul_one 1⟩, fun x => Subtype.ext (Subsingleton.elim x.1 1)⟩

private lemma involutionCount_one : involutionCount 1 = 1 := by
  rw [involutionCount, Fintype.card_eq_one_iff]
  refine ⟨⟨1, mul_one 1⟩, fun x => Subtype.ext (Subsingleton.elim x.1 1)⟩

private lemma involutionCount_succ_succ (n : ℕ) :
    involutionCount (n + 2) = involutionCount (n + 1) + (n + 1) * involutionCount n := by
  simp only [involutionCount]
  rw [Fintype.card_congr (invEquiv n), Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-! ### Section 3: Main conjuncts -/

private theorem part3_bridge : ∀ n : ℕ, (involutionCount n : ℤ) = t n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · simp [involutionCount_zero, t]
    · simp [involutionCount_one, t]
    · rw [involutionCount_succ_succ, t]
      push_cast
      rw [ih (k + 1) (by omega), ih k (by omega)]

private theorem part1_parent :
    ∀ n : ℕ, 2 ≤ n →
      a n + 2 * (-2 * (n : ℤ) + 1) * a (n - 1) +
        2 * ((n : ℤ) - 1) * (2 * (n : ℤ) - 3) * a (n - 2) = 0 := by
  rintro (_ | _ | m) hn
  · omega
  · omega
  rw [show m + 1 + 1 - 2 = m by omega, a, a, a,
    show 2 * (m + 1 + 1) = 2 * m + 2 + 2 by ring,
    show 2 * (m + 1 + 1 - 1) = 2 * m + 2 by omega, t, t, t]
  push_cast
  ring

private theorem part2_combinatorial :
    ∀ n : ℕ, 2 ≤ n →
      aInv n + 2 * (-2 * (n : ℤ) + 1) * aInv (n - 1) +
        2 * ((n : ℤ) - 1) * (2 * (n : ℤ) - 3) * aInv (n - 2) = 0 := by
  intro n hn
  have hbridge (k : ℕ) : aInv k = a k := part3_bridge (2 * k)
  rw [hbridge n, hbridge (n - 1), hbridge (n - 2)]
  exact part1_parent n hn

end OMA.S_oeis_a066223_c2.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a066223_c2.main :=
  ⟨OMA.S_oeis_a066223_c2.Proof.part1_parent,
   OMA.S_oeis_a066223_c2.Proof.part2_combinatorial,
   OMA.S_oeis_a066223_c2.Proof.part3_bridge⟩
