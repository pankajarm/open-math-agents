import OMAStatements.S_mo_420581
import Mathlib

open OMA.S_mo_420581

theorem W43_sum_succ (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), ((2 : ℕ) ^ i + 1)) + 1 = 2 ^ (k + 1) + (k + 1) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h2 : (2 : ℕ) ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    omega

theorem OMA.solution : type_of% @OMA.S_mo_420581.main := by
  intro p n hp hn F _ _ _ hF solver candidates b₀ hb₀ hprim g
  classical
  have hcardU : Fintype.card Fˣ = p ^ n - 1 := by rw [Fintype.card_units, hF]
  have hattempt : ∀ t b r, attempt solver candidates g t = some (b, r) →
      b ∈ candidates ∧ orderOf b = p ^ n - 1 ∧ r = orderOf g := by
    intro t b r hsome
    rw [attempt, List.findSome?_eq_some_iff] at hsome
    obtain ⟨l₁, a, l₂, hl, hfa, -⟩ := hsome
    have hamem : a ∈ candidates := by
      rw [hl]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    by_cases hall : candidates.all (fun h => (checkedLog solver t a h).isSome) = true
    · rw [if_pos hall, Option.map_eq_some_iff] at hfa
      obtain ⟨e, he, hbr⟩ := hfa
      have hae : a ^ e.val = g := by
        rw [checkedLog, Option.filter_eq_some_iff] at he
        simpa using he.2
      obtain ⟨e₀, he₀⟩ : ∃ e₀, checkedLog solver t a b₀ = some e₀ := by
        have := (List.all_eq_true.mp hall) b₀ hb₀
        exact Option.ne_none_iff_exists'.mp (by simpa using Option.isSome_iff_ne_none.mp (by simpa using this))
      have hae₀ : a ^ e₀.val = b₀ := by
        rw [checkedLog, Option.filter_eq_some_iff] at he₀
        simpa using he₀.2
      have hdvd1 : orderOf b₀ ∣ orderOf a := by
        refine orderOf_dvd_of_pow_eq_one ?_
        rw [← hae₀, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      have horda : orderOf a = p ^ n - 1 := by
        refine Nat.dvd_antisymm ?_ ?_
        · rw [← hcardU]
          exact orderOf_dvd_card
        · rw [← hprim]
          exact hdvd1
      obtain ⟨hb, hr⟩ : a = b ∧ (p ^ n - 1) / Nat.gcd (p ^ n - 1) e.val = r :=
        ⟨congrArg Prod.fst hbr, congrArg Prod.snd hbr⟩
      subst hb
      subst hr
      exact ⟨hamem, horda, by rw [← hae, orderOf_pow, horda]⟩
    · rw [if_neg hall] at hfa
      exact absurd hfa (by simp)
  have hround : ∀ k b r, throughRound (attempt solver candidates g) k = some (b, r) →
      ∃ t, attempt solver candidates g t = some (b, r) := by
    intro k
    induction k with
    | zero => intro b r h; exact ⟨1, h⟩
    | succ k ih =>
      intro b r h
      rw [throughRound] at h
      rcases hk : throughRound (attempt solver candidates g) k with _ | z
      · rw [hk] at h
        exact ⟨2 ^ (k + 1), h⟩
      · rw [hk] at h
        have h' : z = (b, r) := Option.some.inj (h : (some z : Option (Fˣ × ℕ)) = some (b, r))
        exact ih b r (by rw [hk, h'])
  refine ⟨?_, ?_⟩
  · intro k b r hsome
    obtain ⟨t, ht⟩ := hround k b r hsome
    obtain ⟨hmem, hord, hr⟩ := hattempt t b r ht
    refine ⟨hmem, hord, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hr]; exact orderOf_pos g
    · rw [hr]; exact pow_orderOf_eq_one g
    · intro x hx hgx
      rw [hr]
      exact orderOf_le_of_pow_eq_one hx hgx
    · rw [hr]
  · intro T hT hsolve
    have h2k : T ≤ 2 ^ Nat.clog 2 T := Nat.le_pow_clog (by norm_num) T
    have hck : ∀ h ∈ g :: candidates,
        (checkedLog solver (2 ^ Nat.clog 2 T) b₀ h).isSome = true := by
      intro h hh
      obtain ⟨e, he, hbe⟩ := hsolve (2 ^ Nat.clog 2 T) h2k h hh
      rw [checkedLog, he]
      simp [hbe]
    have hprobe : ∃ y, attempt solver candidates g (2 ^ Nat.clog 2 T) = some y := by
      rw [← Option.ne_none_iff_exists']
      intro hnone
      rw [attempt, List.findSome?_eq_none_iff] at hnone
      have hb := hnone b₀ hb₀
      rw [if_pos (List.all_eq_true.mpr fun x hx => hck x (List.mem_cons_of_mem _ hx))] at hb
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp
        (Option.isSome_iff_ne_none.mp (hck g (List.mem_cons_self ..)))
      rw [he] at hb
      simp at hb
    obtain ⟨y, hy⟩ := hprobe
    have hisSome : ∀ (k : ℕ) (w : Fˣ × ℕ), attempt solver candidates g (2 ^ k) = some w →
        (throughRound (attempt solver candidates g) k).isSome = true := by
      intro k w hw
      cases k with
      | zero =>
        have h1 : attempt solver candidates g 1 = some w := hw
        show (attempt solver candidates g 1).isSome = true
        rw [h1]
        rfl
      | succ j =>
        show ((throughRound (attempt solver candidates g) j).orElse
          (fun () => attempt solver candidates g (2 ^ (j + 1)))).isSome = true
        rcases hj : throughRound (attempt solver candidates g) j with _ | z
        · show (attempt solver candidates g (2 ^ (j + 1))).isSome = true
          rw [hw]
          rfl
        · rfl
    have hts : ∃ b r, throughRound (attempt solver candidates g) (Nat.clog 2 T) = some (b, r) := by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hisSome (Nat.clog 2 T) y hy)
      exact ⟨w.1, w.2, by rw [hw]⟩
    obtain ⟨b, r, hbr⟩ := hts
    refine ⟨Nat.clog 2 T, b, r, hbr, ?_⟩
    rw [totalBudget]
    have hsum : (∑ i ∈ Finset.range (Nat.clog 2 T + 1), ((2 : ℕ) ^ i + 1)) ≤ 8 * T := by
      have hkey := W43_sum_succ (Nat.clog 2 T)
      rcases Nat.lt_or_ge T 2 with h1 | h1
      · have hT1 : T = 1 := by omega
        subst hT1
        rw [Nat.clog_one_right]
        norm_num [Finset.sum_range_succ]
      · have h3 : 1 ≤ Nat.clog 2 T := Nat.clog_pos (by norm_num) h1
        have h2 : (2 : ℕ) ^ (Nat.clog 2 T - 1) < T := by
          simpa [Nat.pred_eq_sub_one] using
            Nat.pow_pred_clog_lt_self (b := 2) (x := T) (by norm_num) (by omega)
        have h4 : (2 : ℕ) ^ (Nat.clog 2 T + 1) = 4 * 2 ^ (Nat.clog 2 T - 1) := by
          have h6 : Nat.clog 2 T + 1 = (Nat.clog 2 T - 1) + 2 := by omega
          rw [h6]
          ring
        have h5 : Nat.clog 2 T - 1 < 2 ^ (Nat.clog 2 T - 1) := Nat.lt_two_pow_self
        omega
    calc candidates.length * (candidates.length + 1) *
          (∑ i ∈ Finset.range (Nat.clog 2 T + 1), ((2 : ℕ) ^ i + 1))
        ≤ candidates.length * (candidates.length + 1) * (8 * T) :=
          Nat.mul_le_mul_left _ hsum
      _ = 8 * candidates.length * (candidates.length + 1) * T := by ring
