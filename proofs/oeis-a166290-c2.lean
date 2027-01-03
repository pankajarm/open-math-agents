import OMAStatements.S_oeis_a166290_c2

/-!
Proof of OMA.S_oeis_a166290_c2.main.
Credit: @pankajarm (corrected edition oeis-a166290-c2).
The ODE recurrence proof (`parent_rec`) is adapted from `proofs/oeis-a166290.lean` on upstream
main by @mikkolaaks0 (PR 292535), building on @PrimordialAA, @kristianstoyl (PR 58430),
@ivillar (first proof, PR 24470), and @vivanpoddar (statement, PR 19093).
-/

namespace OMA.P_oeis_a166290_c2

open PowerSeries OMA.S_oeis_a166290_c2

private noncomputable abbrev Diff := d⁄dX ℚ

private lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

private lemma constantCoeff_subst_eq {f u : ℚ⟦X⟧} (hu0 : u.constantCoeff = 0) :
    constantCoeff (f.subst u) = constantCoeff f := by
  have hu : HasSubst u := .of_constantCoeff_zero' hu0
  have hf : (f - C (constantCoeff f)).constantCoeff = 0 := by simp
  have h0 := PowerSeries.constantCoeff_subst_eq_zero hu0 (f - C (constantCoeff f)) hf
  rw [← coe_substAlgHom hu, map_sub] at h0
  change constantCoeff
    ((substAlgHom hu) f - (substAlgHom hu) (algebraMap ℚ ℚ⟦X⟧ (constantCoeff f))) = 0 at h0
  rw [AlgHom.commutes, coe_substAlgHom hu] at h0
  change constantCoeff (f.subst u - C (constantCoeff f)) = 0 at h0
  simp only [map_sub, constantCoeff_C] at h0
  exact sub_eq_zero.mp h0

private lemma S_constantCoeff : constantCoeff S = 1 := by
  rw [S, constantCoeff_subst_eq (by simp [R])]
  simp [PowerSeries.binomialSeries]

private lemma ode (S0 V T : ℚ⟦X⟧) (q : T = V * S0) :
    2 * S0 ^ 2 * V * Diff T = (2 * S0 ^ 2 * Diff V + V * Diff (S0 ^ 2)) * T := by
  rw [q]; simp; ring

private lemma parent_rec : ∀ n : ℕ, 6 ≤ n →
    (-60283 * (n : ℚ) ^ 2 + 198489 * (n : ℚ) + 638110) * a n
      + (-60283 * (n : ℚ) ^ 2 - 13090 * (n : ℚ) + 236862) * a (n - 1)
      + (588710 * (n : ℚ) ^ 2 - 2858167 * (n : ℚ) + 437486) * a (n - 2)
      + (-32043 * (n : ℚ) ^ 2 + 2024290 * (n : ℚ) - 2826488) * a (n - 3)
      + (134686 * (n : ℚ) ^ 2 + 585099 * (n : ℚ) - 3417942) * a (n - 4)
      + (-514307 * (n : ℚ) ^ 2 + 4366464 * (n : ℚ) - 8945002) * a (n - 5)
      + (166729 * (n : ℚ) ^ 2 - 1863662 * (n : ℚ) + 5179728) * a (n - 6) = 0 := by
  have s : S ^ 2 = R := S_sq
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      -C 241132 * Diff (Diff A) * X - C 241132 * Diff (Diff A) * X ^ 2 +
        C 2354840 * Diff (Diff A) * X ^ 3 - C 128172 * Diff (Diff A) * X ^ 4 +
        C 538744 * Diff (Diff A) * X ^ 5 - C 2057228 * Diff (Diff A) * X ^ 6 +
        C 666916 * Diff (Diff A) * X ^ 7 + C 1517352 * Diff A + C 188772 * Diff A * X -
        C 9077828 * Diff A * X ^ 2 + C 7712644 * Diff A * X ^ 3 + C 5034116 * Diff A * X ^ 4 +
        C 3065260 * Diff A * X ^ 5 - C 1452404 * Diff A * X ^ 6 + C 758676 * A +
        C 1749944 * A * X - C 3336964 * A * X ^ 2 - C 6836000 * A * X ^ 3 -
        C 1897492 * A * X ^ 4 + C 1570976 * A * X ^ 5 =
      C 3175824 * X ^ 3 + C 6912540 * X ^ 4 + C 1167768 * X ^ 5 + C 118572 * X ^ 6 := by
    refine mul_left_cancel₀
      (a := (2 - 11 * X + 14 * X ^ 2 + 27 * X ^ 4 - 41 * X ^ 5 - 16 * X ^ 6 - 36 * X ^ 7 +
        21 * X ^ 8 + X ^ 9 + 8 * X ^ 10 - 6 * X ^ 11 + X ^ 12 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4)
      (A * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4) -
        (-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg Diff h
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-60283 * X - 60283 * X ^ 2 + 588710 * X ^ 3 - 32043 * X ^ 4
      + 134686 * X ^ 5 - 514307 * X ^ 6 + 166729 * X ^ 7) * h2 + (379338 - 254222 * X
      - 3475117 * X ^ 2 + 953316 * X ^ 3 - 17731 * X ^ 4 + 5075740 * X ^ 5
      - 2030391 * X ^ 6) * h
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

private lemma mem_allWords_iff (m : ℕ) (p : List Step) :
    p ∈ allWords m ↔ p.length = m := by
  induction m generalizing p with
  | zero =>
    simp [allWords]
  | succ m ih =>
    simp only [allWords, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp [hl]
    · intro hlen
      cases p with
      | nil => simp at hlen
      | cons s rest =>
        cases s
        · left; exact ⟨rest, by simpa using hlen, rfl⟩
        · right; exact ⟨rest, by simpa using hlen, rfl⟩

private lemma mem_validDyckPaths_iff (n : ℕ) (p : List Step) :
    p ∈ validDyckPaths n ↔ p.length = 2 * n ∧ isDyck p = true ∧ noTriple p = true := by
  simp [validDyckPaths, mem_allWords_iff, Bool.and_eq_true]

private lemma dyckFrom_append_zero (p q : List Step) :
    ∀ h : ℕ, dyckFrom 0 p = true → dyckFrom h (p ++ q) = dyckFrom h q := by
  have hgen : ∀ (p q : List Step) (k h : ℕ),
      (∀ d, dyckFrom k p = true → dyckFrom (k + d) (p ++ q) = dyckFrom d q) := by
    intro p
    induction p with
    | nil =>
      intro q k h d hk
      simp only [dyckFrom, beq_iff_eq] at hk
      subst hk
      simp
    | cons s rest ih =>
      intro q k h d hk
      cases s with
      | U =>
        simp only [dyckFrom] at hk
        simp only [List.cons_append, dyckFrom]
        have := ih q (k + 1) 0 d hk
        rwa [show k + 1 + d = k + d + 1 by omega] at this
      | D =>
        cases k with
        | zero => simp [dyckFrom] at hk
        | succ k' =>
          simp only [dyckFrom] at hk
          simp only [List.cons_append]
          have hsub : k' + 1 + d = (k' + d) + 1 := by omega
          rw [hsub, dyckFrom]
          exact ih q k' 0 d hk
  intro h hp
  simpa using hgen p q 0 0 h hp

private lemma dyckFrom_even_length (p : List Step) :
    ∀ h : ℕ, dyckFrom h p = true → Even (h + p.length) := by
  induction p with
  | nil =>
    intro h hh
    simp only [dyckFrom, beq_iff_eq] at hh
    subst hh
    simp
  | cons s rest ih =>
    intro h hh
    cases s with
    | U =>
      have h1 := ih (h + 1) hh
      simp only [List.length_cons]
      obtain ⟨k, hk⟩ := h1
      exact ⟨k, by omega⟩
    | D =>
      cases h with
      | zero => simp [dyckFrom] at hh
      | succ h' =>
        have h1 := ih h' hh
        simp only [List.length_cons]
        obtain ⟨k, hk⟩ := h1
        exact ⟨k + 1, by omega⟩

private lemma dyck_start_U {p : List Step} (hp : isDyck p = true) (hne : p ≠ []) :
    ∃ rest, p = Step.U :: rest := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons s rest =>
    cases s with
    | U => exact ⟨rest, rfl⟩
    | D => simp [isDyck, dyckFrom] at hp

private lemma exists_append_singleton {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ front last, l = front ++ [last] := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], x, rfl⟩
    | cons y ys =>
      obtain ⟨f, last, hfl⟩ := ih (by simp)
      exact ⟨x :: f, last, by simp [hfl]⟩

private lemma dyck_end_D {p : List Step} (hp : isDyck p = true) (hne : p ≠ []) :
    ∃ front, p = front ++ [Step.D] := by
  have haux : ∀ (l : List Step) (h : ℕ), dyckFrom h (l ++ [Step.U]) = false := by
    intro l
    induction l with
    | nil => intro h; simp [dyckFrom]
    | cons s rest ih =>
      intro h
      cases s with
      | U => exact ih (h + 1)
      | D =>
        cases h with
        | zero => simp [dyckFrom]
        | succ h' => exact ih h'
  obtain ⟨front, last, rfl⟩ := exists_append_singleton hne
  cases last with
  | D => exact ⟨front, rfl⟩
  | U =>
    have hf := haux front 0
    simp [isDyck, hf] at hp

private def splitFirstReturn : ℕ → List Step → List Step × List Step
  | 0, Step.D :: rest => ([], rest)
  | h + 1, Step.D :: rest =>
      let ab := splitFirstReturn h rest
      (Step.D :: ab.1, ab.2)
  | h, Step.U :: rest =>
      let ab := splitFirstReturn (h + 1) rest
      (Step.U :: ab.1, ab.2)
  | _, [] => ([], [])

private lemma splitFirstReturn_spec (rest : List Step) :
    ∀ h : ℕ, dyckFrom (h + 1) rest = true →
      let ab := splitFirstReturn h rest
      rest = ab.1 ++ Step.D :: ab.2 ∧ dyckFrom h ab.1 = true ∧ dyckFrom 0 ab.2 = true := by
  induction rest with
  | nil =>
    intro h hh
    simp [dyckFrom] at hh
  | cons s tail ih =>
    intro h hh
    cases s with
    | U =>
      simp only [dyckFrom] at hh
      have hsub := ih (h + 1) hh
      simp only [splitFirstReturn, List.cons_append, dyckFrom]
      exact ⟨congrArg (Step.U :: ·) hsub.1, hsub.2.1, hsub.2.2⟩
    | D =>
      cases h with
      | zero =>
        simp only [dyckFrom] at hh
        simp [splitFirstReturn, dyckFrom, hh]
      | succ h' =>
        simp only [dyckFrom] at hh
        have hsub := ih h' hh
        simp only [splitFirstReturn, List.cons_append, dyckFrom]
        exact ⟨congrArg (Step.D :: ·) hsub.1, hsub.2.1, hsub.2.2⟩

private lemma dyckFrom_pos_never_zero (p q : List Step) (hp : dyckFrom 0 p = true) :
    splitFirstReturn 0 (p ++ Step.D :: q) = (p, q) := by
  have hgen : ∀ (p q : List Step) (h : ℕ), dyckFrom h p = true →
      splitFirstReturn h (p ++ Step.D :: q) = (p, q) := by
    intro p
    induction p with
    | nil =>
      intro q h hh
      simp only [dyckFrom, beq_iff_eq] at hh
      subst hh
      simp [splitFirstReturn]
    | cons s rest ih =>
      intro q h hh
      cases s with
      | U =>
        simp only [dyckFrom] at hh
        simp only [List.cons_append, splitFirstReturn, ih q (h + 1) hh]
      | D =>
        cases h with
        | zero => simp [dyckFrom] at hh
        | succ h' =>
          simp only [dyckFrom] at hh
          simp only [List.cons_append, splitFirstReturn, ih q h' hh]
  exact hgen p q 0 hp

private def startsUD : List Step → Bool
  | Step.U :: Step.D :: _ => true
  | _ => false

private def endsUD (p : List Step) : Bool :=
  match p.reverse with
  | Step.D :: Step.U :: _ => true
  | _ => false

private lemma endsUD_iff (p : List Step) :
    endsUD p = true ↔ ∃ front, p = front ++ [Step.U, Step.D] := by
  constructor
  · intro h
    unfold endsUD at h
    cases hr : p.reverse with
    | nil => simp [hr] at h
    | cons s1 t1 =>
      cases s1 with
      | U => simp [hr] at h
      | D =>
        cases t1 with
        | nil => simp [hr] at h
        | cons s2 t2 =>
          cases s2 with
          | D => simp [hr] at h
          | U =>
            refine ⟨t2.reverse, ?_⟩
            have := congrArg List.reverse hr
            simpa using this
  · rintro ⟨front, rfl⟩
    simp [endsUD]

private lemma noTriple_of_append_left {a b : List Step} (h : noTriple (a ++ b) = true) :
    noTriple a = true := by
  induction a with
  | nil => rfl
  | cons s1 t1 ih =>
    cases t1 with
    | nil => cases s1 <;> rfl
    | cons s2 t2 =>
      cases t2 with
      | nil => cases s1 <;> cases s2 <;> rfl
      | cons s3 t3 =>
        cases s1 <;> cases s2 <;> cases s3 <;>
          simp only [List.cons_append, noTriple] at h ⊢
        all_goals first | exact absurd h (by decide) | exact ih h

private lemma noTriple_of_append_right {a b : List Step} (h : noTriple (a ++ b) = true) :
    noTriple b = true := by
  induction a with
  | nil => simpa using h
  | cons s1 t1 ih =>
    cases t1 with
    | nil =>
      cases b with
      | nil => rfl
      | cons b1 b2 =>
        cases b2 with
        | nil => cases b1 <;> rfl
        | cons b2' b3 =>
          cases s1 <;> cases b1 <;> cases b2' <;> simp [noTriple] at h ⊢ <;> exact h
    | cons s2 t2 =>
      cases t2 with
      | nil =>
        cases b with
        | nil => rfl
        | cons b1 b2 =>
          cases s1 <;> cases s2 <;> cases b1 <;> simp [noTriple] at h ⊢
          all_goals first | exact absurd h (by decide) | exact ih h
      | cons s3 t3 =>
        cases s1 <;> cases s2 <;> cases s3 <;> simp [noTriple] at h ⊢
        all_goals first | exact absurd h (by decide) | exact ih h

private lemma noTriple_cons_tail {s : Step} {t : List Step} (h : noTriple (s :: t) = true) :
    noTriple t = true :=
  noTriple_of_append_right (a := [s]) h

private lemma noTriple_UD_cons {b : List Step} (hb : noTriple b = true) (hbd : isDyck b = true) :
    noTriple (Step.U :: Step.D :: b) = true := by
  cases b with
  | nil => rfl
  | cons s t =>
    cases s with
    | D => simp [isDyck, dyckFrom] at hbd
    | U => simpa [noTriple] using hb

private lemma noTriple_UD_append_D {front b : List Step}
    (ha : noTriple (front ++ [Step.U, Step.D]) = true)
    (hb : noTriple b = true) (hbd : isDyck b = true) :
    noTriple (front ++ [Step.U, Step.D, Step.D] ++ b) = true := by
  induction front with
  | nil =>
    cases b with
    | nil => rfl
    | cons s t =>
      cases s with
      | D => simp [isDyck, dyckFrom] at hbd
      | U => simpa [noTriple] using hb
  | cons s1 t1 ih =>
    cases t1 with
    | nil =>
      cases s1 with
      | U =>
        have hsub := ih (noTriple_cons_tail ha)
        simpa [noTriple] using hsub
      | D =>
        have hsub := ih (noTriple_cons_tail ha)
        simpa [noTriple] using hsub
    | cons s2 t2 =>
      cases t2 with
      | nil =>
        cases s1 <;> cases s2
        · simp [noTriple] at ha
        · have hsub := ih (noTriple_cons_tail ha)
          simpa [noTriple] using hsub
        · have hsub := ih (noTriple_cons_tail ha)
          simpa [noTriple] using hsub
        · have hsub := ih (noTriple_cons_tail ha)
          simpa [noTriple] using hsub
      | cons s3 t3 =>
        cases s1 <;> cases s2 <;> cases s3 <;> simp only [List.cons_append, noTriple] at ha ⊢
        all_goals first | exact absurd ha (by decide) | exact ih ha

private lemma noTriple_U_A_D_B {a b : List Step}
    (ha : noTriple a = true) (hb : noTriple b = true) (hbd : isDyck b = true)
    (haK : a = [] ∨ (startsUD a = true ∧ endsUD a = true)) :
    noTriple (Step.U :: a ++ Step.D :: b) = true := by
  rcases haK with rfl | ⟨hs, he⟩
  · exact noTriple_UD_cons hb hbd
  · obtain ⟨front, hfeq⟩ := (endsUD_iff a).mp he
    have h1 : noTriple (a ++ Step.D :: b) = true := by
      rw [hfeq]
      have hrew : front ++ [Step.U, Step.D] ++ Step.D :: b =
          front ++ [Step.U, Step.D, Step.D] ++ b := by simp [List.append_assoc]
      rw [hrew]
      exact noTriple_UD_append_D (hfeq ▸ ha) hb hbd
    cases a with
    | nil => simp [startsUD] at hs
    | cons s1 t1 =>
      cases s1 with
      | D => simp [startsUD] at hs
      | U =>
        cases t1 with
        | nil => simp [startsUD] at hs
        | cons s2 t2 =>
          cases s2 with
          | U => simp [startsUD] at hs
          | D => simpa [noTriple] using h1

private lemma inner_is_K {a b : List Step}
    (had : isDyck a = true) (hnt : noTriple (Step.U :: a ++ Step.D :: b) = true) :
    a = [] ∨ (startsUD a = true ∧ endsUD a = true) := by
  by_cases ha0 : a = []
  · exact Or.inl ha0
  · right
    obtain ⟨rest, hreq⟩ := dyck_start_U had ha0
    have hs : startsUD a = true := by
      rw [hreq] at hnt ⊢
      cases rest with
      | nil =>
        rw [hreq] at had
        simp [isDyck, dyckFrom] at had
      | cons s t =>
        cases s with
        | U => simp [noTriple] at hnt
        | D => rfl
    obtain ⟨front, hfeq⟩ := dyck_end_D had ha0
    have he : endsUD a = true := by
      have hfront_ne : front ≠ [] := by
        intro hf0
        rw [hf0] at hfeq
        rw [hfeq] at had
        simp [isDyck, dyckFrom] at had
      obtain ⟨front', last', hfl⟩ := exists_append_singleton hfront_ne
      cases last' with
      | U =>
        rw [endsUD_iff]
        exact ⟨front', by rw [hfeq, hfl, List.append_assoc]; rfl⟩
      | D =>
        have hbad : noTriple ([Step.D, Step.D, Step.D] ++ b) = true := by
          have hsub := noTriple_of_append_right (a := Step.U :: front')
            (b := [Step.D, Step.D, Step.D] ++ b)
          apply hsub
          have heq : (Step.U :: front') ++ ([Step.D, Step.D, Step.D] ++ b) =
              Step.U :: a ++ Step.D :: b := by
            rw [hfeq, hfl]
            simp [List.append_assoc]
          rwa [heq]
        simp [noTriple] at hbad
    exact ⟨hs, he⟩

private lemma countUDUD_UD_cons (b : List Step) :
    countUDUD (Step.U :: Step.D :: b) = countUDUD b + if startsUD b = true then 1 else 0 := by
  cases b with
  | nil => simp [countUDUD, startsUD]
  | cons s1 t1 =>
    cases s1 with
    | D => simp [countUDUD, startsUD]
    | U =>
      cases t1 with
      | nil => simp [countUDUD, startsUD]
      | cons s2 t2 =>
        cases s2 with
        | U => simp [countUDUD, startsUD]
        | D =>
          simp only [countUDUD, startsUD, ↓reduceIte]
          omega

private lemma countUDUD_UDD_append (front b : List Step) :
    countUDUD (front ++ [Step.U, Step.D, Step.D] ++ b) =
      countUDUD (front ++ [Step.U, Step.D]) + countUDUD b := by
  induction front with
  | nil =>
    simp [countUDUD]
  | cons s1 t1 ih =>
    cases t1 with
    | nil =>
      cases s1 <;> simp [countUDUD] at ih ⊢
    | cons s2 t2 =>
      cases t2 with
      | nil =>
        cases s1 <;> cases s2 <;> simp [countUDUD] at ih ⊢
      | cons s3 t3 =>
        cases t3 with
        | nil =>
          cases s1 <;> cases s2 <;> cases s3 <;> simp [countUDUD] at ih ⊢
        | cons s4 t4 =>
          cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;>
            simp only [List.cons_append, countUDUD] at ih ⊢ <;> omega

private lemma countUDUD_U_A_D_B {a b : List Step}
    (haK : a = [] ∨ (startsUD a = true ∧ endsUD a = true)) :
    countUDUD (Step.U :: a ++ Step.D :: b) =
      countUDUD a + countUDUD b + if a = [] ∧ startsUD b = true then 1 else 0 := by
  rcases haK with rfl | ⟨hs, he⟩
  · simpa [countUDUD] using countUDUD_UD_cons b
  · have ha_ne : a ≠ [] := by intro h; rw [h] at hs; simp [startsUD] at hs
    obtain ⟨front, hfeq⟩ := (endsUD_iff a).mp he
    have hU : countUDUD (Step.U :: (a ++ Step.D :: b)) = countUDUD (a ++ Step.D :: b) := by
      cases a with
      | nil => exact (ha_ne rfl).elim
      | cons s1 t1 =>
        cases s1 with
        | D => simp [startsUD] at hs
        | U => simp [countUDUD]
    rw [List.cons_append, hU, hfeq]
    have hrew : front ++ [Step.U, Step.D] ++ Step.D :: b =
        front ++ [Step.U, Step.D, Step.D] ++ b := by simp [List.append_assoc]
    rw [hrew, countUDUD_UDD_append]
    simp

private def D_set (n : ℕ) : Finset (List Step) := validDyckPaths n
private def S_set (n : ℕ) : Finset (List Step) := (D_set n).filter fun p => startsUD p
private def E_set (n : ℕ) : Finset (List Step) := (D_set n).filter fun p => endsUD p
private def M_set (n : ℕ) : Finset (List Step) := (D_set n).filter fun p => startsUD p && endsUD p
private def K_set (n : ℕ) : Finset (List Step) := if n = 0 then {[]} else M_set n

private def cD (n : ℕ) : ℚ := ((D_set n).card : ℚ)
private def cS (n : ℕ) : ℚ := ((S_set n).card : ℚ)
private def cE (n : ℕ) : ℚ := ((E_set n).card : ℚ)
private def cM (n : ℕ) : ℚ := ((M_set n).card : ℚ)
private def cK (n : ℕ) : ℚ := ((K_set n).card : ℚ)

private def wD (n : ℕ) : ℚ := (∑ p ∈ D_set n, countUDUD p : ℚ)
private def wE (n : ℕ) : ℚ := (∑ p ∈ E_set n, countUDUD p : ℚ)
private def wM (n : ℕ) : ℚ := (∑ p ∈ M_set n, countUDUD p : ℚ)

private lemma D_set_zero : D_set 0 = {[]} := by
  ext p
  cases p <;> simp [D_set, mem_validDyckPaths_iff, isDyck, dyckFrom, noTriple]

private lemma M_set_zero : M_set 0 = ∅ := by
  ext p
  cases p <;> simp [M_set, D_set_zero, startsUD]

private lemma E_set_zero : E_set 0 = ∅ := by
  ext p
  cases p <;> simp [E_set, D_set_zero, endsUD]

private lemma S_set_zero : S_set 0 = ∅ := by
  ext p
  cases p <;> simp [S_set, D_set_zero, startsUD]

private lemma mem_K_set_iff (i : ℕ) (a : List Step) :
    a ∈ K_set i ↔
      a.length = 2 * i ∧ isDyck a = true ∧ noTriple a = true ∧
        (a = [] ∨ (startsUD a = true ∧ endsUD a = true)) := by
  cases i with
  | zero =>
    simp only [K_set, ↓reduceIte, Finset.mem_singleton, Nat.mul_zero]
    constructor
    · rintro rfl; simp [isDyck, dyckFrom, noTriple]
    · rintro ⟨hlen, _, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ i' =>
    simp only [K_set, Nat.succ_ne_zero, ↓reduceIte, M_set, Finset.mem_filter, D_set,
      mem_validDyckPaths_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hlen, hd, hnt⟩, hs, he⟩
      exact ⟨hlen, hd, hnt, Or.inr ⟨hs, he⟩⟩
    · rintro ⟨hlen, hd, hnt, rfl | ⟨hs, he⟩⟩
      · simp at hlen
      · exact ⟨⟨hlen, hd, hnt⟩, hs, he⟩

private lemma cK_eq (n : ℕ) : cK n = (if n = 0 then 1 else 0) + cM n := by
  cases n with
  | zero => simp [cK, K_set, cM, M_set_zero]
  | succ n => simp [cK, K_set, cM]

private lemma cS_succ (n : ℕ) : cS (n + 1) = cD n := by
  unfold cS cD
  norm_cast
  refine Finset.card_bij (fun p _ => p.drop 2) ?_ ?_ ?_
  · intro p hp
    simp only [S_set, Finset.mem_filter, D_set, mem_validDyckPaths_iff] at hp
    obtain ⟨⟨hlen, hd, hnt⟩, hs⟩ := hp
    cases p with
    | nil => simp [startsUD] at hs
    | cons s1 t1 =>
      cases s1 with
      | D => simp [startsUD] at hs
      | U =>
        cases t1 with
        | nil => simp [startsUD] at hs
        | cons s2 t2 =>
          cases s2 with
          | U => simp [startsUD] at hs
          | D =>
            simp only [List.drop_succ_cons, List.drop_zero, D_set, mem_validDyckPaths_iff]
            refine ⟨by simp at hlen; omega, ?_, noTriple_cons_tail (noTriple_cons_tail hnt)⟩
            simpa [isDyck, dyckFrom] using hd
  · intro p1 hp1 p2 hp2 heq
    simp only [S_set, Finset.mem_filter] at hp1 hp2
    cases p1 with
    | nil => simp [startsUD] at hp1
    | cons s1 t1 =>
      cases s1 with
      | D => simp [startsUD] at hp1
      | U =>
        cases t1 with
        | nil => simp [startsUD] at hp1
        | cons s2 t2 =>
          cases s2 with
          | U => simp [startsUD] at hp1
          | D =>
            cases p2 with
            | nil => simp [startsUD] at hp2
            | cons r1 u1 =>
              cases r1 with
              | D => simp [startsUD] at hp2
              | U =>
                cases u1 with
                | nil => simp [startsUD] at hp2
                | cons r2 u2 =>
                  cases r2 with
                  | U => simp [startsUD] at hp2
                  | D =>
                    simp only [List.drop_succ_cons, List.drop_zero] at heq
                    rw [heq]
  · intro b hb
    simp only [D_set, mem_validDyckPaths_iff] at hb
    refine ⟨Step.U :: Step.D :: b, ?_, by simp⟩
    simp only [S_set, Finset.mem_filter, D_set, mem_validDyckPaths_iff]
    refine ⟨⟨by simp [hb.1]; omega, ?_, noTriple_UD_cons hb.2.2 hb.2.1⟩, rfl⟩
    simpa [isDyck, dyckFrom] using hb.2.1

private lemma first_return_sum_D (n : ℕ) (f : List Step → ℚ) :
    (∑ p ∈ D_set (n + 1), f p) =
      ∑ i ∈ Finset.range (n + 1),
        ∑ a ∈ K_set i, ∑ b ∈ D_set (n - i), f (Step.U :: a ++ Step.D :: b) := by
  have hsig :
      (∑ i ∈ Finset.range (n + 1),
        ∑ a ∈ K_set i, ∑ b ∈ D_set (n - i), f (Step.U :: a ++ Step.D :: b)) =
      ∑ x ∈ ((Finset.range (n + 1)).sigma K_set).sigma (fun ia => D_set (n - ia.1)),
        f (Step.U :: x.1.2 ++ Step.D :: x.2) := by
    simp [Finset.sum_sigma]
  rw [hsig]
  refine Finset.sum_bij (fun p hp =>
    let ab := splitFirstReturn 0 p.tail
    ⟨⟨ab.1.length / 2, ab.1⟩, ab.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [D_set, mem_validDyckPaths_iff] at hp
    obtain ⟨hlen, hd, hnt⟩ := hp
    have hne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    obtain ⟨rest, rfl⟩ := dyck_start_U hd hne
    have hspec := splitFirstReturn_spec rest 0 (by simpa [isDyck, dyckFrom] using hd)
    set ab := splitFirstReturn 0 rest
    obtain ⟨hrest, ha_dyck, hb_dyck⟩ := hspec
    have ha_even : Even ab.1.length := by simpa using dyckFrom_even_length ab.1 0 ha_dyck
    obtain ⟨ia, hia⟩ := ha_even
    have hb_even : Even ab.2.length := by simpa using dyckFrom_even_length ab.2 0 hb_dyck
    obtain ⟨ib, hib⟩ := hb_even
    have hlen_sum : ab.1.length + ab.2.length + 2 = 2 * (n + 1) := by
      rw [List.length_cons, hrest, List.length_append, List.length_cons] at hlen
      omega
    have hia_le : ia < n + 1 := by omega
    have hnt' : noTriple (Step.U :: ab.1 ++ Step.D :: ab.2) = true := by
      simpa [hrest] using hnt
    have haK := inner_is_K (by simpa [isDyck] using ha_dyck) hnt'
    have ha_nt : noTriple ab.1 = true :=
      noTriple_of_append_left (noTriple_cons_tail hnt')
    have hb_nt : noTriple ab.2 = true :=
      noTriple_cons_tail (noTriple_of_append_right (a := Step.U :: ab.1) (by simpa using hnt'))
    simp only [Finset.mem_sigma, Finset.mem_range, mem_K_set_iff, D_set, mem_validDyckPaths_iff,
      List.tail_cons]
    change (ab.1.length / 2 < n + 1 ∧
        ab.1.length = 2 * (ab.1.length / 2) ∧ isDyck ab.1 = true ∧ noTriple ab.1 = true ∧
          (ab.1 = [] ∨ startsUD ab.1 = true ∧ endsUD ab.1 = true)) ∧
      ab.2.length = 2 * (n - ab.1.length / 2) ∧ isDyck ab.2 = true ∧ noTriple ab.2 = true
    refine ⟨⟨by omega, ⟨by omega, ha_dyck, ha_nt, haK⟩⟩, ⟨by omega, hb_dyck, hb_nt⟩⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [D_set, mem_validDyckPaths_iff] at hp1 hp2
    have hne1 : p1 ≠ [] := by intro h; rw [h] at hp1; simp at hp1
    have hne2 : p2 ≠ [] := by intro h; rw [h] at hp2; simp at hp2
    obtain ⟨r1, rfl⟩ := dyck_start_U hp1.2.1 hne1
    obtain ⟨r2, rfl⟩ := dyck_start_U hp2.2.1 hne2
    have hs1 := (splitFirstReturn_spec r1 0 (by simpa [isDyck, dyckFrom] using hp1.2.1)).1
    have hs2 := (splitFirstReturn_spec r2 0 (by simpa [isDyck, dyckFrom] using hp2.2.1)).1
    simp only [List.tail_cons, Sigma.mk.inj_iff, heq_eq_eq] at heq
    rw [hs1, hs2, heq.1.2, heq.2]
  · intro ⟨⟨i, a⟩, b⟩ hab
    simp only [Finset.mem_sigma, Finset.mem_range, mem_K_set_iff, D_set, mem_validDyckPaths_iff] at hab
    obtain ⟨⟨hi, ⟨halen, had, hant, haK⟩⟩, ⟨hblen, hbd, hbnt⟩⟩ := hab
    refine ⟨Step.U :: a ++ Step.D :: b, ?_, ?_⟩
    · simp only [D_set, mem_validDyckPaths_iff]
      refine ⟨by simp [halen, hblen]; omega, ?_, noTriple_U_A_D_B hant hbnt hbd haK⟩
      simp only [isDyck, List.cons_append, dyckFrom]
      rw [dyckFrom_append_zero a (Step.D :: b) 1 had, dyckFrom]
      exact hbd
    · simp only [List.cons_append, List.tail_cons]
      have hsp := dyckFrom_pos_never_zero a b had
      simp only [hsp, halen, show 2 * i / 2 = i by omega]
  · intro p hp
    simp only [D_set, mem_validDyckPaths_iff] at hp
    have hne : p ≠ [] := by intro h; rw [h] at hp; simp at hp
    obtain ⟨r, rfl⟩ := dyck_start_U hp.2.1 hne
    have hs := (splitFirstReturn_spec r 0 (by simpa [isDyck, dyckFrom] using hp.2.1)).1
    simp only [List.tail_cons, List.cons_append]
    rw [← hs]

private lemma first_return_sum_E (n : ℕ) (f : List Step → ℚ) :
    (∑ p ∈ E_set (n + 1), f p) =
      (if n = 0 then f [Step.U, Step.D] else 0) +
      ∑ i ∈ Finset.range (n + 1),
        ∑ a ∈ K_set i, ∑ b ∈ E_set (n - i), f (Step.U :: a ++ Step.D :: b) := by
  have hdisj : Disjoint
      (if n = 0 then ({[Step.U, Step.D]} : Finset (List Step)) else ∅)
      ((E_set (n + 1)).filter fun p => p ≠ [Step.U, Step.D]) := by
    split_ifs <;> simp
  have hunion : E_set (n + 1) =
      (if n = 0 then ({[Step.U, Step.D]} : Finset (List Step)) else ∅) ∪
      ((E_set (n + 1)).filter fun p => p ≠ [Step.U, Step.D]) := by
    ext p
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · intro hp
        by_cases hUD : p = [Step.U, Step.D]
        · exact Or.inl hUD
        · exact Or.inr ⟨hp, hUD⟩
      · rintro (rfl | ⟨hp, _⟩)
        · simp [E_set, D_set, mem_validDyckPaths_iff, isDyck, dyckFrom, noTriple, endsUD]
        · exact hp
    · simp only [hn0, ↓reduceIte, Finset.empty_union, Finset.mem_filter, iff_self_and]
      intro hp hUD
      simp only [E_set, Finset.mem_filter, D_set, mem_validDyckPaths_iff] at hp
      rw [hUD] at hp
      simp at hp
      omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · split_ifs <;> simp
  · have hsig :
        (∑ i ∈ Finset.range (n + 1),
          ∑ a ∈ K_set i, ∑ b ∈ E_set (n - i), f (Step.U :: a ++ Step.D :: b)) =
        ∑ x ∈ ((Finset.range (n + 1)).sigma K_set).sigma (fun ia => E_set (n - ia.1)),
          f (Step.U :: x.1.2 ++ Step.D :: x.2) := by
      simp [Finset.sum_sigma]
    rw [hsig]
    refine Finset.sum_bij (fun p hp =>
      let ab := splitFirstReturn 0 p.tail
      ⟨⟨ab.1.length / 2, ab.1⟩, ab.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, E_set, D_set, mem_validDyckPaths_iff] at hp
      obtain ⟨⟨⟨hlen, hd, hnt⟩, he⟩, hneUD⟩ := hp
      have hne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      obtain ⟨rest, rfl⟩ := dyck_start_U hd hne
      have hspec := splitFirstReturn_spec rest 0 (by simpa [isDyck, dyckFrom] using hd)
      set ab := splitFirstReturn 0 rest
      obtain ⟨hrest, ha_dyck, hb_dyck⟩ := hspec
      have ha_even : Even ab.1.length := by simpa using dyckFrom_even_length ab.1 0 ha_dyck
      obtain ⟨ia, hia⟩ := ha_even
      have hb_even : Even ab.2.length := by simpa using dyckFrom_even_length ab.2 0 hb_dyck
      obtain ⟨ib, hib⟩ := hb_even
      have hlen_sum : ab.1.length + ab.2.length + 2 = 2 * (n + 1) := by
        rw [List.length_cons, hrest, List.length_append, List.length_cons] at hlen
        omega
      have hnt' : noTriple (Step.U :: ab.1 ++ Step.D :: ab.2) = true := by
        simpa [hrest] using hnt
      have haK := inner_is_K (by simpa [isDyck] using ha_dyck) hnt'
      have ha_nt : noTriple ab.1 = true :=
        noTriple_of_append_left (noTriple_cons_tail hnt')
      have hb_nt : noTriple ab.2 = true :=
        noTriple_cons_tail (noTriple_of_append_right (a := Step.U :: ab.1) (by simpa using hnt'))
      have hb_ne : ab.2 ≠ [] := by
        intro hb0
        rw [hb0] at hrest
        rcases haK with ha0 | ⟨_, hae⟩
        · rw [ha0] at hrest
          exact hneUD (by simpa using congrArg (Step.U :: ·) hrest)
        · obtain ⟨front, hfeq⟩ := (endsUD_iff ab.1).mp hae
          have hp_eq : Step.U :: rest = (Step.U :: front ++ [Step.U]) ++ [Step.D, Step.D] := by
            rw [hrest, hfeq]; simp [List.append_assoc]
          rw [hp_eq] at he
          simp [endsUD] at he
      have hb_end : endsUD ab.2 = true := by
        obtain ⟨front, hfeq⟩ := (endsUD_iff (Step.U :: rest)).mp he
        have hb_len_ge2 : 2 ≤ ab.2.length := by
          cases h2 : ab.2 with
          | nil => exact (hb_ne h2).elim
          | cons x xs =>
            cases xs with
            | nil => rw [h2] at hib; simp at hib; omega
            | cons _ _ => simp
        have hrev := congrArg List.reverse (show Step.U :: ab.1 ++ Step.D :: ab.2 =
            front ++ [Step.U, Step.D] by simpa [hrest] using hfeq)
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.append_assoc] at hrev
        unfold endsUD
        cases hrb : ab.2.reverse with
        | nil => simp [List.reverse_eq_nil_iff.mp hrb] at hb_len_ge2
        | cons r1 t1 =>
          cases t1 with
          | nil =>
            have : ab.2.reverse.length = 1 := by simp [hrb]
            simp at this; omega
          | cons r2 t2 =>
            rw [hrb] at hrev
            simp only [List.cons_append] at hrev
            have h1 := List.cons.inj hrev
            have h2 := List.cons.inj h1.2
            rw [h1.1, h2.1]
      simp only [Finset.mem_sigma, Finset.mem_range, mem_K_set_iff, E_set, Finset.mem_filter,
        D_set, mem_validDyckPaths_iff, List.tail_cons]
      change (ab.1.length / 2 < n + 1 ∧
          ab.1.length = 2 * (ab.1.length / 2) ∧ isDyck ab.1 = true ∧ noTriple ab.1 = true ∧
            (ab.1 = [] ∨ startsUD ab.1 = true ∧ endsUD ab.1 = true)) ∧
        (ab.2.length = 2 * (n - ab.1.length / 2) ∧ isDyck ab.2 = true ∧ noTriple ab.2 = true) ∧
          endsUD ab.2 = true
      refine ⟨⟨by omega, ⟨by omega, ha_dyck, ha_nt, haK⟩⟩, ⟨⟨by omega, hb_dyck, hb_nt⟩, hb_end⟩⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter, E_set, D_set, mem_validDyckPaths_iff] at hp1 hp2
      have hne1 : p1 ≠ [] := by intro h; rw [h] at hp1; simp at hp1
      have hne2 : p2 ≠ [] := by intro h; rw [h] at hp2; simp at hp2
      obtain ⟨r1, rfl⟩ := dyck_start_U hp1.1.1.2.1 hne1
      obtain ⟨r2, rfl⟩ := dyck_start_U hp2.1.1.2.1 hne2
      have hs1 := (splitFirstReturn_spec r1 0 (by simpa [isDyck, dyckFrom] using hp1.1.1.2.1)).1
      have hs2 := (splitFirstReturn_spec r2 0 (by simpa [isDyck, dyckFrom] using hp2.1.1.2.1)).1
      simp only [List.tail_cons, Sigma.mk.inj_iff, heq_eq_eq] at heq
      rw [hs1, hs2, heq.1.2, heq.2]
    · intro ⟨⟨i, a⟩, b⟩ hab
      simp only [Finset.mem_sigma, Finset.mem_range, mem_K_set_iff, E_set, Finset.mem_filter,
        D_set, mem_validDyckPaths_iff] at hab
      obtain ⟨⟨hi, ⟨halen, had, hant, haK⟩⟩, ⟨⟨hblen, hbd, hbnt⟩, hbe⟩⟩ := hab
      obtain ⟨fb, hfbeq⟩ := (endsUD_iff b).mp hbe
      have hneUD : Step.U :: a ++ Step.D :: b ≠ [Step.U, Step.D] := by
        intro heq
        have hlen := congrArg List.length heq
        rw [hfbeq] at hlen
        simp at hlen
        omega
      refine ⟨Step.U :: a ++ Step.D :: b, ?_, ?_⟩
      · simp only [Finset.mem_filter, E_set, D_set, mem_validDyckPaths_iff]
        refine ⟨⟨⟨by simp [halen, hblen]; omega, ?_, noTriple_U_A_D_B hant hbnt hbd haK⟩, ?_⟩,
          hneUD⟩
        · simp only [isDyck, List.cons_append, dyckFrom]
          rw [dyckFrom_append_zero a (Step.D :: b) 1 had, dyckFrom]
          exact hbd
        · rw [endsUD_iff]
          exact ⟨Step.U :: a ++ Step.D :: fb, by rw [hfbeq]; simp [List.append_assoc]⟩
      · simp only [List.cons_append, List.tail_cons]
        have hsp := dyckFrom_pos_never_zero a b had
        simp only [hsp, halen, show 2 * i / 2 = i by omega]
    · intro p hp
      simp only [Finset.mem_filter, E_set, D_set, mem_validDyckPaths_iff] at hp
      have hne : p ≠ [] := by intro h; rw [h] at hp; simp at hp
      obtain ⟨r, rfl⟩ := dyck_start_U hp.1.1.2.1 hne
      have hs := (splitFirstReturn_spec r 0 (by simpa [isDyck, dyckFrom] using hp.1.1.2.1)).1
      simp only [List.tail_cons, List.cons_append]
      rw [← hs]

private lemma sum_M_succ (n : ℕ) (f : List Step → ℚ) :
    (∑ p ∈ M_set (n + 1), f p) =
      (if n = 0 then f [Step.U, Step.D] else 0) +
      ∑ b ∈ E_set n, f (Step.U :: Step.D :: b) := by
  have hdisj : Disjoint
      (if n = 0 then ({[Step.U, Step.D]} : Finset (List Step)) else ∅)
      ((M_set (n + 1)).filter fun p => p ≠ [Step.U, Step.D]) := by
    split_ifs <;> simp
  have hunion : M_set (n + 1) =
      (if n = 0 then ({[Step.U, Step.D]} : Finset (List Step)) else ∅) ∪
      ((M_set (n + 1)).filter fun p => p ≠ [Step.U, Step.D]) := by
    ext p
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · intro hp
        by_cases hUD : p = [Step.U, Step.D]
        · exact Or.inl hUD
        · exact Or.inr ⟨hp, hUD⟩
      · rintro (rfl | ⟨hp, _⟩)
        · simp [M_set, D_set, mem_validDyckPaths_iff, isDyck, dyckFrom, noTriple, startsUD, endsUD]
        · exact hp
    · simp only [hn0, ↓reduceIte, Finset.empty_union, Finset.mem_filter, iff_self_and]
      intro hp hUD
      simp only [M_set, Finset.mem_filter, D_set, mem_validDyckPaths_iff] at hp
      rw [hUD] at hp
      simp at hp
      omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_bij (fun p _ => p.drop 2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, M_set, D_set, mem_validDyckPaths_iff, Bool.and_eq_true] at hp
      obtain ⟨⟨⟨hlen, hd, hnt⟩, hs, he⟩, hneUD⟩ := hp
      cases p with
      | nil => simp [startsUD] at hs
      | cons s1 t1 =>
        cases s1 with
        | D => simp [startsUD] at hs
        | U =>
          cases t1 with
          | nil => simp [startsUD] at hs
          | cons s2 t2 =>
            cases s2 with
            | U => simp [startsUD] at hs
            | D =>
              have ht2_ne : t2 ≠ [] := fun h => hneUD (by rw [h])
              have ht2_dyck : isDyck t2 = true := by simpa [isDyck, dyckFrom] using hd
              have ht2_even : Even t2.length := by simpa using dyckFrom_even_length t2 0 ht2_dyck
              have ht2_ge2 : 2 ≤ t2.length := by
                cases t2 with
                | nil => exact (ht2_ne rfl).elim
                | cons x xs =>
                  cases xs with
                  | nil => obtain ⟨k, hk⟩ := ht2_even; simp at hk; omega
                  | cons _ _ => simp
              have ht2_end : endsUD t2 = true := by
                obtain ⟨front, hfeq⟩ := (endsUD_iff (Step.U :: Step.D :: t2)).mp he
                have hrev := congrArg List.reverse hfeq
                simp only [List.reverse_cons, List.reverse_append, List.reverse_nil,
                  List.nil_append, List.append_assoc] at hrev
                unfold endsUD
                cases hrt : t2.reverse with
                | nil => simp [List.reverse_eq_nil_iff.mp hrt] at ht2_ge2
                | cons r1 u1 =>
                  cases u1 with
                  | nil =>
                    have : t2.reverse.length = 1 := by simp [hrt]
                    simp at this; omega
                  | cons r2 u2 =>
                    rw [hrt] at hrev
                    simp only [List.cons_append] at hrev
                    have h1 := List.cons.inj hrev
                    have h2 := List.cons.inj h1.2
                    rw [h1.1, h2.1]
              simp only [List.drop_succ_cons, List.drop_zero, E_set, Finset.mem_filter, D_set,
                mem_validDyckPaths_iff]
              exact ⟨⟨by simp at hlen; omega, ht2_dyck, noTriple_cons_tail (noTriple_cons_tail hnt)⟩,
                ht2_end⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter, M_set, Bool.and_eq_true] at hp1 hp2
      cases p1 with
      | nil => simp [startsUD] at hp1
      | cons s1 t1 =>
        cases s1 with
        | D => simp [startsUD] at hp1
        | U =>
          cases t1 with
          | nil => simp [startsUD] at hp1
          | cons s2 t2 =>
            cases s2 with
            | U => simp [startsUD] at hp1
            | D =>
              cases p2 with
              | nil => simp [startsUD] at hp2
              | cons r1 u1 =>
                cases r1 with
                | D => simp [startsUD] at hp2
                | U =>
                  cases u1 with
                  | nil => simp [startsUD] at hp2
                  | cons r2 u2 =>
                    cases r2 with
                    | U => simp [startsUD] at hp2
                    | D =>
                      simp only [List.drop_succ_cons, List.drop_zero] at heq
                      rw [heq]
    · intro b hb
      simp only [E_set, Finset.mem_filter, D_set, mem_validDyckPaths_iff] at hb
      obtain ⟨⟨hblen, hbd, hbnt⟩, hbe⟩ := hb
      obtain ⟨fb, hfbeq⟩ := (endsUD_iff b).mp hbe
      have hneUD : Step.U :: Step.D :: b ≠ [Step.U, Step.D] := by
        intro heq
        have hlen := congrArg List.length heq
        rw [hfbeq] at hlen
        simp at hlen
      refine ⟨Step.U :: Step.D :: b, ?_, by simp⟩
      simp only [Finset.mem_filter, M_set, D_set, mem_validDyckPaths_iff, Bool.and_eq_true]
      refine ⟨⟨⟨by simp [hblen]; omega, ?_, noTriple_UD_cons hbnt hbd⟩, rfl, ?_⟩, hneUD⟩
      · simpa [isDyck, dyckFrom] using hbd
      · rw [endsUD_iff]
        exact ⟨Step.U :: Step.D :: fb, by rw [hfbeq]; simp⟩
    · intro p hp
      simp only [Finset.mem_filter, M_set, Bool.and_eq_true] at hp
      cases p with
      | nil => simp [startsUD] at hp
      | cons s1 t1 =>
        cases s1 with
        | D => simp [startsUD] at hp
        | U =>
          cases t1 with
          | nil => simp [startsUD] at hp
          | cons s2 t2 =>
            cases s2 with
            | U => simp [startsUD] at hp
            | D => simp

private noncomputable def F_ser : ℚ⟦X⟧ := PowerSeries.mk cD
private noncomputable def FE_ser : ℚ⟦X⟧ := PowerSeries.mk cE
private noncomputable def FM_ser : ℚ⟦X⟧ := PowerSeries.mk cM
private noncomputable def K_ser : ℚ⟦X⟧ := PowerSeries.mk cK
private noncomputable def W_ser : ℚ⟦X⟧ := PowerSeries.mk wD
private noncomputable def WE_ser : ℚ⟦X⟧ := PowerSeries.mk wE
private noncomputable def WM_ser : ℚ⟦X⟧ := PowerSeries.mk wM

private lemma K_ser_eq : K_ser = 1 + FM_ser := by
  ext n
  simp [K_ser, FM_ser, cK_eq, coeff_one]

private lemma coeff_mul_eq_sum_range (A B : ℚ⟦X⟧) (n : ℕ) :
    coeff n (A * B) = ∑ i ∈ Finset.range (n + 1), coeff i A * coeff (n - i) B := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j B) n

private lemma F_ser_eq : F_ser = 1 + X * K_ser * F_ser := by
  ext n
  cases n with
  | zero =>
    simp [F_ser, cD, D_set_zero, mul_assoc]
  | succ n =>
    simp only [map_add, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add, mul_assoc,
      coeff_succ_X_mul, coeff_mul_eq_sum_range, F_ser, K_ser, coeff_mk, cD, cK]
    have h := first_return_sum_D n (fun _ => (1 : ℚ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h

private lemma FE_ser_eq : FE_ser = X + X * K_ser * FE_ser := by
  ext n
  cases n with
  | zero =>
    simp [FE_ser, cE, E_set_zero, mul_assoc]
  | succ n =>
    simp only [map_add, coeff_X, mul_assoc, coeff_succ_X_mul, coeff_mul_eq_sum_range,
      FE_ser, K_ser, coeff_mk, cE, cK]
    have h := first_return_sum_E n (fun _ => (1 : ℚ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    simpa [Nat.succ_eq_add_one] using h

private lemma FM_ser_eq : FM_ser = X + X * FE_ser := by
  ext n
  cases n with
  | zero =>
    simp [FM_ser, cM, M_set_zero]
  | succ n =>
    simp only [FM_ser, coeff_mk, map_add, coeff_X, coeff_succ_X_mul, FE_ser, cM, cE]
    have h := sum_M_succ n (fun _ => (1 : ℚ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    simpa [Nat.succ_eq_add_one] using h

private lemma FE_eq_X_mul_F : FE_ser = X * F_ser := by
  have h1 : (1 - X * K_ser) * F_ser = 1 := by linear_combination F_ser_eq
  have h2 : (1 - X * K_ser) * FE_ser = X := by linear_combination FE_ser_eq
  calc
    FE_ser = 1 * FE_ser := (one_mul _).symm
    _ = ((1 - X * K_ser) * F_ser) * FE_ser := by rw [h1]
    _ = F_ser * ((1 - X * K_ser) * FE_ser) := by ring
    _ = F_ser * X := by rw [h2]
    _ = X * F_ser := mul_comm _ _

private lemma FM_eq_poly : FM_ser = X + X ^ 2 * F_ser := by
  rw [FM_ser_eq, FE_eq_X_mul_F]
  ring

private lemma F_quad : X ^ 3 * F_ser ^ 2 - (1 - X - X ^ 2) * F_ser + 1 = 0 := by
  have h1 := F_ser_eq
  rw [K_ser_eq, FM_eq_poly] at h1
  linear_combination -h1

private lemma S_eq_F : S = 1 - X - X ^ 2 - 2 * X ^ 3 * F_ser := by
  have hsq : S ^ 2 = (1 - X - X ^ 2 - 2 * X ^ 3 * F_ser) ^ 2 := by
    rw [S_sq, R]
    linear_combination -4 * X ^ 3 * F_quad
  have hdiff : (S + (1 - X - X ^ 2 - 2 * X ^ 3 * F_ser)) *
      (S - (1 - X - X ^ 2 - 2 * X ^ 3 * F_ser)) = 0 := by
    linear_combination hsq
  have hunit : IsUnit (S + (1 - X - X ^ 2 - 2 * X ^ 3 * F_ser)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [S_constantCoeff, ← map_ofNat C]
  exact sub_eq_zero.mp (hunit.mul_left_cancel (by simpa [mul_zero] using hdiff))

private lemma W_ser_eq :
    W_ser = X * WM_ser * F_ser + X * K_ser * W_ser + X ^ 2 * F_ser := by
  ext n
  cases n with
  | zero =>
    simp [W_ser, wD, D_set_zero, countUDUD, mul_assoc, pow_succ]
  | succ n =>
    have hcoeff : coeff (n + 1) W_ser =
        ∑ i ∈ Finset.range (n + 1),
          ∑ a ∈ K_set i, ∑ b ∈ D_set (n - i),
            ((countUDUD a : ℚ) + (countUDUD b : ℚ) +
              if a = [] ∧ startsUD b = true then 1 else 0) := by
      simp only [W_ser, coeff_mk, wD]
      rw [first_return_sum_D n (fun p => (countUDUD p : ℚ))]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a ha
      have haK := (mem_K_set_iff i a).mp ha
      apply Finset.sum_congr rfl
      intro b _
      have hcnt := countUDUD_U_A_D_B (b := b) haK.2.2.2
      rw [hcnt]
      push_cast
      split_ifs <;> ring
    rw [hcoeff]
    have hsplit :
        (∑ i ∈ Finset.range (n + 1), ∑ a ∈ K_set i, ∑ b ∈ D_set (n - i),
          ((countUDUD a : ℚ) + (countUDUD b : ℚ) +
            if a = [] ∧ startsUD b = true then 1 else 0)) =
        (∑ i ∈ Finset.range (n + 1), wM i * cD (n - i)) +
        (∑ i ∈ Finset.range (n + 1), cK i * wD (n - i)) +
        cS n := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl
          intro i _
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, cD]
          rw [mul_comm]
          congr 1
          cases i with
          | zero => simp [K_set, wM, M_set_zero, countUDUD]
          | succ i' => simp [K_set, wM]
        · apply Finset.sum_congr rfl
          intro i _
          simp only [Finset.sum_const, nsmul_eq_mul, cK, wD]
      · rw [Finset.sum_range_succ']
        have hrest : ∑ k ∈ Finset.range n, ∑ a ∈ K_set (k + 1), ∑ b ∈ D_set (n - (k + 1)),
            (if a = [] ∧ startsUD b = true then (1 : ℚ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          apply Finset.sum_eq_zero
          intro a ha
          have hlen := ((mem_K_set_iff (k + 1) a).mp ha).1
          have ha_ne : a ≠ [] := by intro h; rw [h] at hlen; simp at hlen
          simp [ha_ne]
        rw [hrest, zero_add]
        simp only [K_set, ↓reduceIte, Finset.sum_singleton, true_and, Nat.sub_zero,
          Finset.sum_boole, S_set, cS]
    rw [hsplit]
    have hX2 : coeff (n + 1) (X ^ 2 * F_ser) = cS n := by
      cases n with
      | zero =>
        simp [coeff_X_pow_mul', cS, S_set_zero]
      | succ m =>
        rw [coeff_X_pow_mul']
        simp [F_ser, cS_succ]
    rw [map_add, map_add, hX2]
    simp only [mul_assoc, coeff_succ_X_mul, coeff_mul_eq_sum_range,
      WM_ser, F_ser, K_ser, W_ser, coeff_mk]

private lemma WE_ser_eq :
    WE_ser = X * WM_ser * FE_ser + X * K_ser * WE_ser + X * FM_ser := by
  ext n
  cases n with
  | zero =>
    simp [WE_ser, wE, E_set_zero, mul_assoc]
  | succ n =>
    have hcoeff : coeff (n + 1) WE_ser =
        ∑ i ∈ Finset.range (n + 1),
          ∑ a ∈ K_set i, ∑ b ∈ E_set (n - i),
            ((countUDUD a : ℚ) + (countUDUD b : ℚ) +
              if a = [] ∧ startsUD b = true then 1 else 0) := by
      simp only [WE_ser, coeff_mk, wE]
      rw [first_return_sum_E n (fun p => (countUDUD p : ℚ))]
      have h0 : (if n = 0 then (countUDUD [Step.U, Step.D] : ℚ) else 0) = 0 := by
        split_ifs <;> simp [countUDUD]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a ha
      have haK := (mem_K_set_iff i a).mp ha
      apply Finset.sum_congr rfl
      intro b _
      have hcnt := countUDUD_U_A_D_B (b := b) haK.2.2.2
      rw [hcnt]
      push_cast
      split_ifs <;> ring
    rw [hcoeff]
    have hsplit :
        (∑ i ∈ Finset.range (n + 1), ∑ a ∈ K_set i, ∑ b ∈ E_set (n - i),
          ((countUDUD a : ℚ) + (countUDUD b : ℚ) +
            if a = [] ∧ startsUD b = true then 1 else 0)) =
        (∑ i ∈ Finset.range (n + 1), wM i * cE (n - i)) +
        (∑ i ∈ Finset.range (n + 1), cK i * wE (n - i)) +
        cM n := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl
          intro i _
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, cE]
          rw [mul_comm]
          congr 1
          cases i with
          | zero => simp [K_set, wM, M_set_zero, countUDUD]
          | succ i' => simp [K_set, wM]
        · apply Finset.sum_congr rfl
          intro i _
          simp only [Finset.sum_const, nsmul_eq_mul, cK, wE]
      · rw [Finset.sum_range_succ']
        have hrest : ∑ k ∈ Finset.range n, ∑ a ∈ K_set (k + 1), ∑ b ∈ E_set (n - (k + 1)),
            (if a = [] ∧ startsUD b = true then (1 : ℚ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          apply Finset.sum_eq_zero
          intro a ha
          have hlen := ((mem_K_set_iff (k + 1) a).mp ha).1
          have ha_ne : a ≠ [] := by intro h; rw [h] at hlen; simp at hlen
          simp [ha_ne]
        rw [hrest, zero_add]
        simp only [K_set, ↓reduceIte, Finset.sum_singleton, true_and, Nat.sub_zero,
          Finset.sum_boole, cM]
        norm_cast
        congr 1
        ext p
        simp [E_set, M_set, and_assoc, and_comm]
    rw [hsplit]
    simp only [map_add, mul_assoc, coeff_succ_X_mul, coeff_mul_eq_sum_range,
      WM_ser, FE_ser, K_ser, WE_ser, FM_ser, coeff_mk]

private lemma WM_ser_eq : WM_ser = X * WE_ser + X * FM_ser := by
  ext n
  cases n with
  | zero =>
    simp [WM_ser, wM, M_set_zero]
  | succ n =>
    simp only [WM_ser, coeff_mk, wM, map_add, coeff_succ_X_mul, WE_ser, FM_ser, wE, cM]
    rw [sum_M_succ n (fun p => (countUDUD p : ℚ))]
    have h0 : (if n = 0 then (countUDUD [Step.U, Step.D] : ℚ) else 0) = 0 := by
      split_ifs <;> simp [countUDUD]
    rw [h0, zero_add]
    have hcongr :
        (∑ b ∈ E_set n, (countUDUD (Step.U :: Step.D :: b) : ℚ)) =
        (∑ b ∈ E_set n, ((countUDUD b : ℚ) + if startsUD b = true then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [countUDUD_UD_cons b]
      push_cast
      split_ifs <;> ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_boole]
    congr 1
    norm_cast
    congr 1
    ext p
    simp [E_set, M_set, and_assoc, and_comm]

private lemma gf_identity :
    2 * X ^ 2 * R * PowerSeries.mk (fun n => (aComb n : ℚ)) =
      (-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) +
        (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S := by
  have hW_eq : PowerSeries.mk (fun n => (aComb n : ℚ)) = W_ser := by
    ext n
    simp [W_ser, wD, aComb, D_set]
  rw [hW_eq]
  have hF1 : (1 - X * K_ser) * F_ser = 1 := by linear_combination F_ser_eq
  have hFS : 1 - X ^ 3 * F_ser ^ 2 = F_ser * S := by
    rw [S_eq_F]
    linear_combination F_quad
  have hW1 : W_ser = X * F_ser ^ 2 * WM_ser + X ^ 2 * F_ser ^ 2 := by
    have h := congrArg (fun p => F_ser * p) (show (1 - X * K_ser) * W_ser =
      X * WM_ser * F_ser + X ^ 2 * F_ser by linear_combination W_ser_eq)
    linear_combination h - W_ser * hF1
  have hWE1 : WE_ser = X ^ 2 * F_ser ^ 2 * WM_ser + X * F_ser * FM_ser := by
    have h := congrArg (fun p => F_ser * p) (show (1 - X * K_ser) * WE_ser =
      X ^ 2 * F_ser * WM_ser + X * FM_ser by
        have := WE_ser_eq
        rw [FE_eq_X_mul_F] at this
        linear_combination this)
    linear_combination h - WE_ser * hF1
  have hWM1 : F_ser * S * WM_ser = X * (1 + X * F_ser) * FM_ser := by
    have h := WM_ser_eq
    rw [hWE1] at h
    linear_combination -WM_ser * hFS + h
  have hSW : S * W_ser = X ^ 2 * F_ser * (1 + X * F_ser) * FM_ser + X ^ 2 * F_ser ^ 2 * S := by
    have h := congrArg (fun p => S * p) hW1
    linear_combination h + X * F_ser * hWM1
  have h2R : 2 * X ^ 2 * R * W_ser = 2 * X ^ 2 * S * (S * W_ser) := by
    rw [← S_sq]; ring
  rw [h2R, hSW, FM_eq_poly]
  have hS2 : S ^ 2 - (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) = 0 := by
    rw [S_sq, R]; ring
  have h2F : 2 * X ^ 3 * F_ser - (1 - X - X ^ 2 - S) = 0 := by
    linear_combination S_eq_F
  apply mul_left_cancel₀ (a := (X : ℚ⟦X⟧) ^ 2)
    (ne_of_apply_ne (coeff 2) (by simp [coeff_X_pow]))
  linear_combination
    (2 * F_ser * S * X ^ 6 + 2 * S * X ^ 5 - 2 * S * X ^ 4 + 2 * S * X ^ 3 +
      2 * X ^ 7 - 4 * X ^ 6 - 2 * X ^ 5 - 4 * X ^ 4 + 2 * X ^ 3) * F_quad +
    (-S * X ^ 3 + S * X ^ 2 - 2 * S * X + S - X ^ 6 + X ^ 5 + 4 * X ^ 4 + X ^ 3 - 3 * X + 1) *
      h2F +
    (2 * F_ser ^ 2 * X ^ 6 + X ^ 3 - X ^ 2 + 2 * X - 1) * hS2

private lemma aComb_eq_a (n : ℕ) : (aComb n : ℚ) = a n := by
  have hden : 2 * R = (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 : ℚ⟦X⟧) := by
    rw [R]; ring
  have hser :
      X ^ 2 * PowerSeries.mk (fun n => (aComb n : ℚ)) =
        (-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6 +
          (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S) *
        (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 : ℚ⟦X⟧)⁻¹ := by
    apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
    rw [← hden]
    linear_combination gf_identity
  have hc := congrArg (coeff (n + 2)) hser
  rw [coeff_X_pow_mul'] at hc
  simpa [a] using hc

private lemma aComb_rec (n : ℕ) (hn : 6 ≤ n) :
    (-60283 * (n : ℤ) ^ 2 + 198489 * (n : ℤ) + 638110) * (aComb n : ℤ)
      + (-60283 * (n : ℤ) ^ 2 - 13090 * (n : ℤ) + 236862) * (aComb (n - 1) : ℤ)
      + (588710 * (n : ℤ) ^ 2 - 2858167 * (n : ℤ) + 437486) * (aComb (n - 2) : ℤ)
      + (-32043 * (n : ℤ) ^ 2 + 2024290 * (n : ℤ) - 2826488) * (aComb (n - 3) : ℤ)
      + (134686 * (n : ℤ) ^ 2 + 585099 * (n : ℤ) - 3417942) * (aComb (n - 4) : ℤ)
      + (-514307 * (n : ℤ) ^ 2 + 4366464 * (n : ℤ) - 8945002) * (aComb (n - 5) : ℤ)
      + (166729 * (n : ℤ) ^ 2 - 1863662 * (n : ℤ) + 5179728) * (aComb (n - 6) : ℤ) = 0 := by
  have hq := parent_rec n hn
  simp only [← aComb_eq_a] at hq
  exact_mod_cast hq

end OMA.P_oeis_a166290_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a166290_c2.main :=
  ⟨OMA.P_oeis_a166290_c2.parent_rec, OMA.P_oeis_a166290_c2.aComb_eq_a,
    OMA.P_oeis_a166290_c2.aComb_rec, OMA.P_oeis_a166290_c2.gf_identity⟩
