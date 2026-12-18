import OMAStatements.S_mo_420581

namespace OMA.P_mo_420581

private lemma throughRound_eq_some_imp {α : Type} (probe : ℕ → Option α) :
    ∀ k a, OMA.S_mo_420581.throughRound probe k = some a → ∃ t, probe t = some a
  | 0, a, h => ⟨1, h⟩
  | k + 1, a, h => by
    simp only [OMA.S_mo_420581.throughRound] at h
    cases hprev : OMA.S_mo_420581.throughRound probe k with
    | none =>
      rw [hprev] at h
      exact ⟨2 ^ (k + 1), h⟩
    | some a' =>
      rw [hprev] at h
      dsimp [Option.orElse] at h
      cases h
      exact throughRound_eq_some_imp probe k a hprev

private lemma throughRound_isSome_of_probe {α : Type} (probe : ℕ → Option α) :
    ∀ k, (probe (2 ^ k)).isSome → (OMA.S_mo_420581.throughRound probe k).isSome
  | 0, h => by simpa [OMA.S_mo_420581.throughRound] using h
  | k + 1, h => by
    simp only [OMA.S_mo_420581.throughRound]
    cases OMA.S_mo_420581.throughRound probe k with
    | none => simpa using h
    | some _ => rfl

private lemma checkedLog_eq_some {G : Type} [Monoid G] [DecidableEq G] {N : ℕ}
    {solver : OMA.S_mo_420581.BoundedLog G N} {t : ℕ} {b h : G} {e : Fin N}
    (he : OMA.S_mo_420581.checkedLog solver t b h = some e) :
    b ^ e.val = h := by
  simp only [OMA.S_mo_420581.checkedLog, Option.filter_eq_some_iff] at he
  exact of_decide_eq_true he.2

private lemma checkedLog_isSome_iff {G : Type} [Monoid G] [DecidableEq G] {N : ℕ}
    {solver : OMA.S_mo_420581.BoundedLog G N} {t : ℕ} {b h : G} :
    (OMA.S_mo_420581.checkedLog solver t b h).isSome → ∃ e : Fin N, b ^ e.val = h := by
  intro hs
  rcases Option.isSome_iff_exists.mp hs with ⟨e, he⟩
  exact ⟨e, checkedLog_eq_some he⟩

private lemma sum_two_pow_add_one :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), ((2 : ℕ) ^ i + 1) = 2 ^ (k + 1) + k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_two_pow_add_one k]
    ring

end OMA.P_mo_420581

theorem OMA.solution : type_of% @OMA.S_mo_420581.main := by
  intro p n _hp _hn F _ _ _ hF solver candidates b₀ hb₀ hprim g
  have hcard : Fintype.card Fˣ = p ^ n - 1 := by
    rw [Fintype.card_units, hF]
  constructor
  · intro k b r hk
    rcases OMA.P_mo_420581.throughRound_eq_some_imp _ k (b, r) hk with ⟨t, ht⟩
    simp only [OMA.S_mo_420581.attempt, List.findSome?_eq_some_iff] at ht
    rcases ht with ⟨l₁, b', l₂, hsplit, hsome, _⟩
    have hb'_mem : b' ∈ candidates := by
      rw [hsplit]
      simp
    split_ifs at hsome with hall
    · simp only [Option.map_eq_some_iff] at hsome
      rcases hsome with ⟨e, he, hpair⟩
      injection hpair with hb_eq hr_eq
      subst hb_eq
      subst hr_eq
      have hb₀_ok : (OMA.S_mo_420581.checkedLog solver t b' b₀).isSome := by
        rw [List.all_eq_true] at hall
        exact hall b₀ hb₀
      rcases OMA.P_mo_420581.checkedLog_isSome_iff hb₀_ok with ⟨e₀, he₀⟩
      have hdvd1 : orderOf b₀ ∣ orderOf b' := by
        apply orderOf_dvd_of_pow_eq_one
        rw [← he₀, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      have hdvd2 : orderOf b' ∣ p ^ n - 1 := by
        rw [← hcard]
        exact orderOf_dvd_card
      rw [hprim] at hdvd1
      have hord_b : orderOf b' = p ^ n - 1 := Nat.dvd_antisymm hdvd2 hdvd1
      have hg_eq : b' ^ e.val = g := OMA.P_mo_420581.checkedLog_eq_some he
      have hord_g : orderOf g = (p ^ n - 1) / Nat.gcd (p ^ n - 1) e.val := by
        rw [← hg_eq, orderOf_pow, hord_b]
      refine ⟨hb'_mem, hord_b, ?_, ?_⟩
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← hord_g]
          exact (isOfFinOrder_of_finite g).orderOf_pos
        · rw [← hord_g]
          exact pow_orderOf_eq_one g
        · intro x hx hgx
          rw [← hord_g]
          exact Nat.le_of_dvd hx (orderOf_dvd_of_pow_eq_one hgx)
      · rw [hord_g]
  · intro T hT hsolver
    let k : ℕ := Nat.log 2 T + 1
    have hTk : T ≤ 2 ^ k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le
    have hlog : 2 ^ Nat.log 2 T ≤ T := Nat.pow_log_le_self 2 (Nat.ne_of_gt hT)
    have h2k : 2 ^ k ≤ 2 * T := by
      change 2 ^ (Nat.log 2 T + 1) ≤ 2 * T
      rw [pow_succ']
      omega
    have hk_le : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have hall : candidates.all (fun h => (OMA.S_mo_420581.checkedLog solver (2 ^ k) b₀ h).isSome) = true := by
      rw [List.all_eq_true]
      intro h hh
      rcases hsolver (2 ^ k) hTk h (List.mem_cons_of_mem g hh) with ⟨e, he, hpow⟩
      rw [OMA.S_mo_420581.checkedLog, he]
      simp [hpow]
    have hg_some : ∃ e, OMA.S_mo_420581.checkedLog solver (2 ^ k) b₀ g = some e := by
      rcases hsolver (2 ^ k) hTk g (List.mem_cons_self ..) with ⟨e, he, hpow⟩
      refine ⟨e, ?_⟩
      rw [OMA.S_mo_420581.checkedLog, he]
      simp [hpow]
    rcases hg_some with ⟨eg, heg⟩
    have hprobe : (OMA.S_mo_420581.attempt solver candidates g (2 ^ k)).isSome := by
      rw [OMA.S_mo_420581.attempt, List.isSome_findSome?, List.any_eq_true]
      refine ⟨b₀, hb₀, ?_⟩
      simp [hall, heg]
    have htr : (OMA.S_mo_420581.throughRound (OMA.S_mo_420581.attempt solver candidates g) k).isSome :=
      OMA.P_mo_420581.throughRound_isSome_of_probe _ k hprobe
    rcases Option.isSome_iff_exists.mp htr with ⟨⟨b, r⟩, hbr⟩
    refine ⟨k, b, r, hbr, ?_⟩
    rw [OMA.S_mo_420581.totalBudget, OMA.P_mo_420581.sum_two_pow_add_one]
    have hsum : 2 ^ (k + 1) + k ≤ 8 * T := by
      rw [pow_succ']
      omega
    calc
      candidates.length * (candidates.length + 1) * (2 ^ (k + 1) + k)
          ≤ candidates.length * (candidates.length + 1) * (8 * T) :=
        Nat.mul_le_mul_left _ hsum
      _ = 8 * candidates.length * (candidates.length + 1) * T := by ring
