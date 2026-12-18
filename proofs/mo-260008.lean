import OMAStatements.S_mo_260008

open OMA.S_mo_260008

namespace OMA.P_mo_260008

/-! ### Binary encoding of bit-vectors `Fin L → Bool` -/

private def encBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | L + 1, α => encBits L α + (if α L then 2 ^ L else 0)

private def decBits (L : Nat) (m : Nat) : Nat → Bool :=
  fun i => if i < L then (m / 2 ^ i) % 2 == 1 else false

private lemma encBits_lt (L : Nat) (α : Nat → Bool) : encBits L α < 2 ^ L := by
  induction L with
  | zero => simp [encBits]
  | succ L ih =>
    simp only [encBits, Nat.pow_succ]
    cases α L <;> simp <;> omega

private lemma encBits_congr (L : Nat) (α β : Nat → Bool) (h : ∀ i, i < L → α i = β i) :
    encBits L α = encBits L β := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [encBits]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h L (Nat.lt_succ_self L)]

private lemma decBits_encBits (L : Nat) (α : Nat → Bool) (i : Nat) (hi : i < L) :
    decBits L (encBits L α) i = α i := by
  induction L with
  | zero => omega
  | succ L ih =>
    simp only [decBits, hi, ↓reduceIte, encBits]
    by_cases hlt : i < L
    · have hdvd : 2 ^ i ∣ 2 ^ L := Nat.pow_dvd_pow 2 (Nat.le_of_lt hlt)
      have h2 : 2 ∣ 2 ^ L / 2 ^ i := by
        have h1 : 2 ^ (i + 1) ∣ 2 ^ L := Nat.pow_dvd_pow 2 hlt
        rcases h1 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [hc, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
      have hmod : (encBits L α + if α L then 2 ^ L else 0) / 2 ^ i % 2 = encBits L α / 2 ^ i % 2 := by
        cases α L
        · simp
        · simp only [↓reduceIte]
          rcases hdvd with ⟨d, hd⟩
          rw [hd, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
          have hd2 : 2 ∣ d := by
            rcases h2 with ⟨c, hc⟩
            have heq : d = 2 ^ L / 2 ^ i := by
              rw [hd, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
            rw [heq, hc]; exact Nat.dvd_mul_right 2 c
          rcases hd2 with ⟨c, hc⟩
          rw [hc]; omega
      rw [hmod]
      simpa [decBits, hlt] using ih hlt
    · have heq : i = L := by omega
      subst heq
      have hlt' : encBits i α < 2 ^ i := encBits_lt i α
      cases hα : α i
      · simp [Nat.div_eq_of_lt hlt']
      · simp only [↓reduceIte]
        have h1 : encBits i α + 2 ^ i = encBits i α + 2 ^ i * 1 := by simp
        rw [h1, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt']
        decide

private lemma encBits_decBits (L m : Nat) (hm : m < 2 ^ L) :
    encBits L (decBits L m) = m := by
  induction L generalizing m with
  | zero =>
    simp only [Nat.pow_zero] at hm
    simp [encBits]; omega
  | succ L ih =>
    simp only [encBits]
    have hlow : encBits L (decBits (L + 1) m) = encBits L (decBits L (m % 2 ^ L)) := by
      refine encBits_congr L _ _ fun i hi => ?_
      simp only [decBits, hi, Nat.lt_succ_of_lt hi, ↓reduceIte]
      have hmod : m / 2 ^ i % 2 = (m % 2 ^ L) / 2 ^ i % 2 := by
        have hq : m = 2 ^ L * (m / 2 ^ L) + m % 2 ^ L := (Nat.div_add_mod m (2 ^ L)).symm
        have hdvd : 2 ^ i ∣ 2 ^ L := Nat.pow_dvd_pow 2 (Nat.le_of_lt hi)
        have h2 : 2 ∣ 2 ^ L / 2 ^ i := by
          have h1 : 2 ^ (i + 1) ∣ 2 ^ L := Nat.pow_dvd_pow 2 hi
          rcases h1 with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          rw [hc, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
        rcases hdvd with ⟨d, hd⟩
        have hd2 : 2 ∣ d := by
          rcases h2 with ⟨c, hc⟩
          have heq : d = 2 ^ L / 2 ^ i := by
            rw [hd, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
          rw [heq, hc]; exact Nat.dvd_mul_right 2 c
        conv_lhs => rw [hq]
        rw [Nat.add_comm, hd, Nat.mul_assoc,
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
        rcases hd2 with ⟨c, hc⟩
        rw [hc, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      rw [hmod]
    rw [hlow, ih (m % 2 ^ L) (Nat.mod_lt m (Nat.pow_pos (by decide : 0 < 2)))]
    simp only [decBits, Nat.lt_succ_self, ↓reduceIte]
    have hdiv : m / 2 ^ L < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
      simpa [Nat.pow_succ, Nat.mul_comm] using hm
    have hq := Nat.div_add_mod m (2 ^ L)
    by_cases h1 : m / 2 ^ L = 0
    · rw [h1] at hq; simp [h1] at hq ⊢; exact hq
    · have h2 : m / 2 ^ L = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hdiv) (Nat.pos_of_ne_zero h1)
      rw [h2] at hq; simp [h2] at hq ⊢; omega

/-! ### `xorList` helpers -/

private lemma xorList_eq_false_of_forall_false (k : Nat) (f : Nat → Bool)
    (hf : ∀ j, j < k → f j = false) : xorList k f = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorList, ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)), hf k (Nat.lt_succ_self k)]
    rfl

private lemma xorList_congr (k : Nat) (f g : Nat → Bool) (h : ∀ j, j < k → f j = g j) :
    xorList k f = xorList k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorList, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private lemma xorList_single_zero (k : Nat) (hk : 1 ≤ k) (f : Nat → Bool)
    (h0 : f 0 = true) (hrest : ∀ j, 0 < j → j < k → f j = false) :
    xorList k f = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [xorList, h0]
    | succ k =>
      change xor (xorList (k + 1) f) (f (k + 1)) = true
      rw [ih (by omega) (fun j hj1 hj2 => hrest j hj1 (Nat.lt_succ_of_lt hj2)),
          hrest (k + 1) (by omega) (Nat.lt_succ_self _)]
      rfl

/-! ### Arithmetic on `eulerChar` -/

private lemma toNat_two_sub_euler (n k : Nat) : (2 - eulerChar n k).toNat = n + k := by
  simp only [eulerChar]
  omega

private lemma toNat_one_sub_euler (n k : Nat) (hk : 1 ≤ k) :
    (1 - eulerChar n k).toNat = n + k - 1 := by
  simp only [eulerChar]
  omega

/-! ### Cardinality witnesses -/

private lemma hasCard_closed (n : Nat) :
    HasCard (IsH1Class n 0) (2 ^ n) := by
  refine ⟨encBits n, decBits n, ?_, ?_⟩
  · intro α ⟨hsupp, _⟩
    refine ⟨encBits_lt n α, ?_⟩
    funext i
    by_cases hi : i < n
    · exact decBits_encBits n α i hi
    · simp only [decBits, hi, ↓reduceIte]
      exact (hsupp i (by omega)).symm
  · intro m hm
    refine ⟨⟨fun i hi => by
      have hni : ¬ (i < n) := by omega
      simp [decBits, hni], rfl⟩, encBits_decBits n m hm⟩

private lemma hasCard_punctured (n k : Nat) (hk : 1 ≤ k) :
    HasCard (IsH1Class n k) (2 ^ (n + k - 1)) := by
  let L := n + k - 1
  let dec : Nat → (Nat → Bool) := fun m i =>
    if i < L then decBits L m i
    else if i = L then xorList (k - 1) (fun j => decBits L m (n + j))
    else false
  refine ⟨encBits L, dec, ?_, ?_⟩
  · intro α ⟨hsupp, hcob⟩
    refine ⟨encBits_lt L α, ?_⟩
    funext i
    dsimp [dec]
    by_cases hi : i < L
    · simp only [hi, ↓reduceIte]
      exact decBits_encBits L α i hi
    · by_cases heq : i = L
      · simp only [heq, ↓reduceIte]
        have hxor_eq : xorList (k - 1) (fun j => decBits L (encBits L α) (n + j)) =
            xorList (k - 1) (fun j => α (n + j)) := by
          refine xorList_congr (k - 1) _ _ fun j hj => ?_
          exact decBits_encBits L α (n + j) (by dsimp [L]; omega)
        rw [hxor_eq]
        have hk1 : k = (k - 1) + 1 := by omega
        have hcob' : xor (xorList (k - 1) (fun j => α (n + j))) (α L) = false := by
          have h1 : coboundary1 n ((k - 1) + 1) α = false := by rwa [← hk1]
          simp only [coboundary1, xorList] at h1
          have hidx : n + (k - 1) = L := by dsimp [L]; omega
          rwa [hidx] at h1
        cases hx : xorList (k - 1) (fun j => α (n + j)) <;> cases ha : α L <;> simp [hx, ha] at hcob' ⊢
      · simp only [hi, heq, ↓reduceIte]
        exact (hsupp i (by dsimp [L] at *; omega)).symm
  · intro m hm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      have h1 : ¬ (i < L) := by dsimp [L]; omega
      have h2 : i ≠ L := by dsimp [L]; omega
      simp [dec, h1, h2]
    · have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1]
      simp only [coboundary1, xorList]
      have h1 : xorList (k - 1) (fun j => dec m (n + j)) =
          xorList (k - 1) (fun j => decBits L m (n + j)) := by
        refine xorList_congr (k - 1) _ _ fun j hj => ?_
        have hlt : n + j < L := by dsimp [L]; omega
        simp [dec, hlt]
      have h2 : dec m (n + (k - 1)) = xorList (k - 1) (fun j => decBits L m (n + j)) := by
        have heq : n + (k - 1) = L := by dsimp [L]; omega
        simp [dec, heq]
      rw [h1, h2, Bool.xor_self]
    · have hcongr : encBits L (dec m) = encBits L (decBits L m) := by
        refine encBits_congr L _ _ fun i hi => ?_
        simp [dec, hi]
      rw [hcongr, encBits_decBits L m hm]

end OMA.P_mo_260008

theorem OMA.solution : type_of% @OMA.S_mo_260008.main := by
  intro n
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rintro ⟨α, _, hcob⟩
    simp [coboundary1, xorList] at hcob
  · rw [OMA.P_mo_260008.toNat_two_sub_euler n 0, Nat.add_zero]
    exact OMA.P_mo_260008.hasCard_closed n
  · intro k hk
    have he1 := OMA.P_mo_260008.toNat_one_sub_euler n k hk
    have he2 := OMA.P_mo_260008.toNat_two_sub_euler n k
    have he3 := OMA.P_mo_260008.toNat_one_sub_euler n (k + 1) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i => decide (i = n), fun i hi => ?_, ?_⟩
      · simp; omega
      · exact OMA.P_mo_260008.xorList_single_zero k hk _ (by simp) (fun j hj1 _ => by simp; omega)
    · rw [he1]
      exact OMA.P_mo_260008.hasCard_punctured n k hk
    · rw [he1, he2]
      have h : n + k = (n + k - 1) + 1 := by omega
      conv_rhs => rw [h, Nat.pow_succ]
      rw [Nat.mul_comm]
    · rw [he1, he2]
      have h : n + k = (n + k - 1) + 1 := by omega
      conv_rhs => rw [h, Nat.pow_succ]
      have hpos : 0 < 2 ^ (n + k - 1) := Nat.pow_pos (by decide)
      omega
    · intro α ⟨hsupp, _⟩
      refine ⟨fun i hi => by simp [restrictClass]; omega, ?_⟩
      exact OMA.P_mo_260008.xorList_eq_false_of_forall_false k _ fun j _ => by
        have hnj : ¬ (n + j < n) := by omega
        simp [restrictClass, hnj]
    · intro α β ⟨hα, _⟩ ⟨hβ, _⟩ hres
      funext i
      by_cases hi : i < n
      · have := congrFun hres i
        simpa [restrictClass, hi] using this
      · rw [hα i (by omega), hβ i (by omega)]
    · rw [he3, he1]
      have h : n + (k + 1) - 1 = (n + k - 1) + 1 := by omega
      rw [h, Nat.pow_succ, Nat.mul_comm]
  · intro β ⟨hsupp, hcob⟩
    refine ⟨β, ⟨?_, rfl⟩, ?_⟩
    · intro i hi
      by_cases heq : i = n
      · subst heq
        simpa [coboundary1, xorList] using hcob
      · exact hsupp i (by omega)
    · funext i
      simp only [restrictClass]
      split_ifs with hi
      · rfl
      · by_cases heq : i = n
        · subst heq
          simpa [coboundary1, xorList] using hcob.symm
        · exact (hsupp i (by omega)).symm
  · rw [OMA.P_mo_260008.toNat_one_sub_euler n 1 (by omega),
        OMA.P_mo_260008.toNat_two_sub_euler n 0]
    simp
