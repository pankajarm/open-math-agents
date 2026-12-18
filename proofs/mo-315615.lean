import OMAStatements.S_mo_315615

namespace OMA_mo_315615

open OMA.S_mo_315615

-- ============================================================
-- Part 1: Shepherdson sufficiency (real-closed integer parts satisfy IOpen)
-- ============================================================

private lemma intPart_lt {R K : Type} [CommRing R] [LinearOrder R] [Field K] [LinearOrder K]
    {ι : R →+* K} (hip : IsIntegerPart ι) {a b : R} : a < b ↔ ι a < ι b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hip.1 a b, hip.1 b a]

private lemma intPart_inj {R K : Type} [CommRing R] [LinearOrder R] [Field K] [LinearOrder K]
    {ι : R →+* K} (hip : IsIntegerPart ι) {a b : R} (h : ι a = ι b) : a = b :=
  le_antisymm ((hip.1 a b).mpr (le_of_eq h)) ((hip.1 b a).mpr (le_of_eq h.symm))

private def qfPolys {R : Type} [CommRing R] : QFFormula R → List (Polynomial R)
  | .polyLe p => [p]
  | .polyLt p => [p]
  | .polyEq p => [p]
  | .neg φ => qfPolys φ
  | .and φ ψ => qfPolys φ ++ qfPolys ψ
  | .or φ ψ => qfPolys φ ++ qfPolys ψ

private lemma evalQF_eq_of_sign_eq {R : Type} [CommRing R] [LinearOrder R]
    (φ : QFFormula R) (x y : R)
    (hsign : ∀ p ∈ qfPolys φ,
      (p.eval x ≤ 0 ↔ p.eval y ≤ 0) ∧
      (p.eval x < 0 ↔ p.eval y < 0) ∧
      (p.eval x = 0 ↔ p.eval y = 0)) :
    evalQF φ x ↔ evalQF φ y := by
  induction φ with
  | polyLe p => exact (hsign p (by simp [qfPolys])).1
  | polyLt p => exact (hsign p (by simp [qfPolys])).2.1
  | polyEq p => exact (hsign p (by simp [qfPolys])).2.2
  | neg φ ih => exact not_congr (ih hsign)
  | and φ ψ ih1 ih2 =>
    exact and_congr
      (ih1 fun p hp => hsign p (List.mem_append_left _ hp))
      (ih2 fun p hp => hsign p (List.mem_append_right _ hp))
  | or φ ψ ih1 ih2 =>
    exact or_congr
      (ih1 fun p hp => hsign p (List.mem_append_left _ hp))
      (ih2 fun p hp => hsign p (List.mem_append_right _ hp))

private lemma poly_sign_const_on_root_free {R K : Type} [CommRing R] [LinearOrder R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ι : R →+* K) (hivp : HasPolyIVP K) (hip : IsIntegerPart ι)
    (p : Polynomial R) {x y : R} (hxy : x < y)
    (hnoroot : ∀ ξ : K, ι x ≤ ξ → ξ ≤ ι y → (p.map ι).eval ξ ≠ 0) :
    (p.eval x ≤ 0 ↔ p.eval y ≤ 0) ∧
    (p.eval x < 0 ↔ p.eval y < 0) ∧
    (p.eval x = 0 ↔ p.eval y = 0) := by
  have hιxy : ι x < ι y := (intPart_lt hip).mp hxy
  have hx_ne : (p.map ι).eval (ι x) ≠ 0 := hnoroot (ι x) le_rfl (le_of_lt hιxy)
  have hy_ne : (p.map ι).eval (ι y) ≠ 0 := hnoroot (ι y) (le_of_lt hιxy) le_rfl
  have hprod_pos : 0 < (p.map ι).eval (ι x) * (p.map ι).eval (ι y) := by
    by_contra hle
    push Not at hle
    obtain ⟨ξ, h1, h2, h3⟩ := hivp (p.map ι) (ι x) (ι y) hιxy hle
    exact hnoroot ξ h1 h2 h3
  have heval : ∀ z : R, (p.map ι).eval (ι z) = ι (p.eval z) := fun z => by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [heval x] at hx_ne hprod_pos
  rw [heval y] at hy_ne hprod_pos
  have hsame : (0 < ι (p.eval x) ∧ 0 < ι (p.eval y)) ∨ (ι (p.eval x) < 0 ∧ ι (p.eval y) < 0) := by
    rcases lt_or_gt_of_ne hx_ne with hx | hx <;> rcases lt_or_gt_of_ne hy_ne with hy | hy
    · exact Or.inr ⟨hx, hy⟩
    · exfalso; have := mul_neg_of_neg_of_pos hx hy; linarith
    · exfalso; have := mul_neg_of_pos_of_neg hx hy; linarith
    · exact Or.inl ⟨hx, hy⟩
  have h0 : ι 0 = 0 := map_zero ι
  rcases hsame with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hx' : 0 < p.eval x := (intPart_lt hip).mpr (by rw [h0]; exact hx)
    have hy' : 0 < p.eval y := (intPart_lt hip).mpr (by rw [h0]; exact hy)
    refine ⟨⟨fun h => absurd h (not_le_of_gt hx'), fun h => absurd h (not_le_of_gt hy')⟩,
            ⟨fun h => absurd h (not_lt_of_gt hx'), fun h => absurd h (not_lt_of_gt hy')⟩,
            ⟨fun h => absurd h (ne_of_gt hx'), fun h => absurd h (ne_of_gt hy')⟩⟩
  · have hx' : p.eval x < 0 := (intPart_lt hip).mpr (by rw [h0]; exact hx)
    have hy' : p.eval y < 0 := (intPart_lt hip).mpr (by rw [h0]; exact hy)
    refine ⟨⟨fun _ => le_of_lt hy', fun _ => le_of_lt hx'⟩,
            ⟨fun _ => hy', fun _ => hx'⟩,
            ⟨fun h => absurd h (ne_of_lt hx'), fun h => absurd h (ne_of_lt hy')⟩⟩

private lemma part1 (R K : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ι : R →+* K)
    (hdisc : IsDiscretelyOrderedRing R) (hivp : HasPolyIVP K) (hip : IsIntegerPart ι) :
    SatisfiesIOpen R := by
  intro φ hφ0 hstep x hx0
  -- Collect all roots in K of nonzero mapped polynomials in qfPolys φ
  let rootsList : List K :=
    (qfPolys φ).flatMap fun p =>
      if h : p.map ι = 0 then [] else (p.map ι).roots.toList
  have hroot_mem : ∀ p ∈ qfPolys φ, ∀ ξ : K, p.map ι ≠ 0 → (p.map ι).eval ξ = 0 → ξ ∈ rootsList := by
    intro p hp ξ hne hev
    simp only [rootsList, List.mem_flatMap]
    refine ⟨p, hp, ?_⟩
    simp only [hne, ↓reduceDIte, Multiset.mem_toList, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hev
  -- Prove by strong induction on the number of roots in (ι a, ι b] that
  -- if 0 ≤ a ≤ b and evalQF φ a, then evalQF φ b!
  have hmain : ∀ (n : ℕ) (a b : R), 0 ≤ a → a ≤ b → evalQF φ a →
      (rootsList.filter fun ξ => decide (ι a < ξ ∧ ξ ≤ ι b)).length ≤ n → evalQF φ b := by
    intro n
    induction n with
    | zero =>
      intro a b ha hab hφa hlen
      have hempty : ∀ ξ ∈ rootsList, ¬ (ι a < ξ ∧ ξ ≤ ι b) := by
        intro ξ hξ hcond
        have hmem : ξ ∈ rootsList.filter (fun ξ => decide (ι a < ξ ∧ ξ ≤ ι b)) := by
          simp [List.mem_filter, hξ, hcond]
        have hpos : 0 < (rootsList.filter (fun ξ => decide (ι a < ξ ∧ ξ ≤ ι b))).length :=
          List.length_pos_of_mem hmem
        omega
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact hφa
      · have h1 : a + 1 ≤ b := by
          have := hdisc (b - a) (sub_pos.mpr hlt)
          linarith
        have hφa1 : evalQF φ (a + 1) := hstep a ha hφa
        rcases eq_or_lt_of_le h1 with rfl | hlt1
        · exact hφa1
        · -- No root of any nonzero p ∈ qfPolys φ lies in [ι (a + 1), ι b]
          refine (evalQF_eq_of_sign_eq φ (a + 1) b ?_).mp hφa1
          intro p hp
          by_cases hp0 : p.map ι = 0
          · have hev0 : ∀ z : R, p.eval z = 0 := fun z => by
              apply intPart_inj hip
              rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, hp0, Polynomial.eval_zero]
            simp [hev0]
          · apply poly_sign_const_on_root_free ι hivp hip p hlt1
            intro ξ hξ1 hξ2 hev
            have hξ_mem := hroot_mem p hp ξ hp0 hev
            have hιa_lt : ι a < ι (a + 1) := (intPart_lt hip).mp (lt_add_one a)
            exact hempty ξ hξ_mem ⟨lt_of_lt_of_le hιa_lt hξ1, hξ2⟩
    | succ n ih =>
      intro a b ha hab hφa hlen
      let S := rootsList.filter fun ξ => decide (ι a < ξ ∧ ξ ≤ ι b)
      by_cases hS : S = []
      · apply ih a b ha hab hφa
        change S.length ≤ n
        rw [hS]; simp
      · -- Pick the minimum element ξ₀ of S
        have hmin : ∃ ξ₀ ∈ S, ∀ ξ ∈ S, ξ₀ ≤ ξ := by
          clear hlen ih
          revert hS
          generalize S = L
          induction L with
          | nil => intro hS; exact absurd rfl hS
          | cons y ys ihs =>
            intro _
            cases ys with
            | nil => exact ⟨y, List.mem_cons_self, fun _ h => by simp at h; rw [h]⟩
            | cons z zs =>
              obtain ⟨m, hm, hle⟩ := ihs (by simp)
              by_cases hym : y ≤ m
              · refine ⟨y, List.mem_cons_self, fun w hw => ?_⟩
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact le_rfl
                · exact le_trans hym (hle w hw')
              · refine ⟨m, List.mem_cons_of_mem y hm, fun w hw => ?_⟩
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact le_of_not_ge hym
                · exact hle w hw'
        obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ := hmin
        have hξ₀_cond : ι a < ξ₀ ∧ ξ₀ ≤ ι b := by
          have := (List.mem_filter.mp hξ₀_mem).2
          simpa using this
        -- Take integer part r of ξ₀: ι r ≤ ξ₀ < ι r + 1 = ι (r + 1)
        obtain ⟨r, hr1, hr2⟩ := hip.2 ξ₀
        have har : a ≤ r := by
          by_contra hlt
          push_neg at hlt
          have : r + 1 ≤ a := by
            have := hdisc (a - r) (sub_pos.mpr hlt); linarith
          have hι : ι (r + 1) ≤ ι a := (hip.1 _ _).mp this
          rw [map_add, map_one] at hι
          linarith
        have hrb : r ≤ b := (hip.1 r b).mpr (le_trans hr1 hξ₀_cond.2)
        -- Step 1: get evalQF φ r (there are NO roots in (ι a, ι r] or r = a, wait: ξ₀ might equal ι r!)
        have hφr : evalQF φ r := by
          rcases eq_or_lt_of_le har with rfl | har_lt
          · exact hφa
          · have ha1_le_r : a + 1 ≤ r := by
              have := hdisc (r - a) (sub_pos.mpr har_lt); linarith
            have hφa1 : evalQF φ (a + 1) := hstep a ha hφa
            rcases eq_or_lt_of_le ha1_le_r with rfl | ha1_lt_r
            · exact hφa1
            · -- Check if r - 1 ≥ a + 1: actually (ι a, ι (r - 1)] has NO roots because ι (r - 1) < ι r ≤ ξ₀!
              have hr_sub : a ≤ r - 1 := by
                have := hdisc (r - a) (sub_pos.mpr har_lt); linarith
              have hφ_rm1 : evalQF φ (r - 1) := by
                apply ih a (r - 1) ha hr_sub hφa
                have hzero : (rootsList.filter fun ξ => decide (ι a < ξ ∧ ξ ≤ ι (r - 1))).length = 0 := by
                  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                  intro ξ hξ hdec
                  simp only [decide_eq_true_eq] at hdec
                  have hξ_le_b : ξ ≤ ι b := le_trans hdec.2 ((hip.1 _ _).mp (by linarith))
                  have hξ_in_S : ξ ∈ S := List.mem_filter.mpr ⟨hξ, by simp [hdec.1, hξ_le_b]⟩
                  have hle_ξ := hξ₀_min ξ hξ_in_S
                  have hlt_r : ι (r - 1) < ι r := (intPart_lt hip).mp (by linarith)
                  linarith
                omega
              have hres := hstep (r - 1) (le_trans ha hr_sub) hφ_rm1
              simpa using hres
        -- Step 2: from evalQF φ r, get evalQF φ (r + 1)
        have hφr1 : evalQF φ (r + 1) := hstep r (le_trans ha har) hφr
        -- If b ≤ r + 1, then either b = r or b = r + 1!
        by_cases hbr1 : b < r + 1
        · have hbr : b = r := by
            by_contra hne
            have hlt : r < b := lt_of_le_of_ne hrb (Ne.symm hne)
            have := hdisc (b - r) (sub_pos.mpr hlt)
            linarith
          rw [hbr]; exact hφr
        · push_neg at hbr1
          -- Now r + 1 ≤ b, and ξ₀ < ι (r + 1), so ξ₀ is NOT in the filter for (ι (r + 1), ι b]!
          apply ih (r + 1) b (by linarith) hbr1 hφr1
          let S' := rootsList.filter fun ξ => decide (ι (r + 1) < ξ ∧ ξ ≤ ι b)
          have hsub : ∀ ξ, ξ ∈ S' → ξ ∈ S := by
            intro ξ hξ
            have ⟨hm, hc⟩ := List.mem_filter.mp hξ
            simp only [decide_eq_true_eq] at hc
            have hιar1 : ι a < ι (r + 1) := (intPart_lt hip).mp (by linarith)
            exact List.mem_filter.mpr ⟨hm, by simp [lt_trans hιar1 hc.1, hc.2]⟩
          have hnot : ξ₀ ∉ S' := by
            intro hξ
            have hc := (List.mem_filter.mp hξ).2
            simp only [decide_eq_true_eq] at hc
            rw [map_add, map_one] at hc
            linarith
          -- S' is a sublist of S omitting ξ₀ ∈ S, so S'.length < S.length ≤ n + 1!
          have hlt_len : S'.length < S.length := by
            have hfilter_lt : ∀ (L : List K) (p q : K → Bool),
                (∀ x, p x = true → q x = true) →
                (∃ x ∈ L, q x = true ∧ p x = false) →
                (L.filter p).length < (L.filter q).length := by
              intro L p q hpq hex
              induction L with
              | nil => rcases hex with ⟨_, h, _⟩; cases h
              | cons y ys ihL =>
                simp only [List.filter_cons]
                by_cases hpy : p y = true
                · have hqy : q y = true := hpq y hpy
                  simp only [hpy, hqy, ↓reduceIte, List.length_cons]
                  rcases hex with ⟨x, hx, hqx, hpx⟩
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · rw [hpy] at hpx; cases hpx
                  · exact Nat.succ_lt_succ (ihL ⟨x, hx', hqx, hpx⟩)
                · have hpyf : p y = false := Bool.eq_false_iff.mpr hpy
                  simp only [hpyf]
                  by_cases hqy : q y = true
                  · simp only [hqy, ↓reduceIte, List.length_cons]
                    have hle_sub : ∀ (M : List K), (M.filter p).length ≤ (M.filter q).length := by
                      intro M; induction M with
                      | nil => exact le_rfl
                      | cons z zs ihM =>
                        simp only [List.filter_cons]
                        by_cases hpz : p z = true
                        · simp [hpz, hpq z hpz]; exact ihM
                        · have hpzf : p z = false := Bool.eq_false_iff.mpr hpz
                          simp only [hpzf]
                          by_cases hqz : q z = true
                          · simp only [hqz, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                          · have hqzf : q z = false := Bool.eq_false_iff.mpr hqz
                            simp only [hqzf]; exact ihM
                    exact Nat.lt_succ_of_le (hle_sub ys)
                  · have hqzf : q y = false := Bool.eq_false_iff.mpr hqy
                    simp only [hqzf]
                    rcases hex with ⟨x, hx, hqx, hpx⟩
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · rw [hqzf] at hqx; cases hqx
                    · exact ihL ⟨x, hx', hqx, hpx⟩
            apply hfilter_lt rootsList
            · intro ξ hξ
              simp only [decide_eq_true_eq] at hξ ⊢
              have hιar1 : ι a < ι (r + 1) := (intPart_lt hip).mp (by linarith)
              exact ⟨lt_trans hιar1 hξ.1, hξ.2⟩
            · refine ⟨ξ₀, (List.mem_filter.mp hξ₀_mem).1, (List.mem_filter.mp hξ₀_mem).2, ?_⟩
              simp only [decide_eq_false_iff_not, not_and]
              intro h1 _
              rw [map_add, map_one] at h1
              linarith
          change S'.length ≤ n
          have hSlen : S.length ≤ n + 1 := hlen
          omega
  exact hmain (rootsList.filter fun ξ => decide (ι 0 < ξ ∧ ξ ≤ ι x)).length 0 x le_rfl hx0 hφ0 le_rfl

-- ============================================================
-- Part 2: Shepherdson necessity (IOpen forces Euclidean division and sign-change bracketing)
-- ============================================================

private lemma part2 (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hdisc : IsDiscretelyOrderedRing R) (hiopen : SatisfiesIOpen R) :
    HasEuclideanDivNat R ∧
    (∀ (p : Polynomial R) (a b : R),
      0 ≤ a → a ≤ b → p.eval a ≤ 0 → 0 < p.eval b →
      ∃ r : R, a ≤ r ∧ r < b ∧ p.eval r ≤ 0 ∧ 0 < p.eval (r + 1)) := by
  have hbracket : ∀ (p : Polynomial R) (a b : R),
      0 ≤ a → a ≤ b → p.eval a ≤ 0 → 0 < p.eval b →
      ∃ r : R, a ≤ r ∧ r < b ∧ p.eval r ≤ 0 ∧ 0 < p.eval (r + 1) := by
    intro p a b ha hab hpa hpb
    by_contra hnone
    push Not at hnone
    -- Apply IOpen to φ(x) := (x < a) ∨ (b < x) ∨ (p.eval x ≤ 0)
    let φ : QFFormula R :=
      QFFormula.or (QFFormula.polyLt (Polynomial.X - Polynomial.C a))
        (QFFormula.or (QFFormula.polyLt (Polynomial.C b - Polynomial.X)) (QFFormula.polyLe p))
    have hφ0 : evalQF φ 0 := by
      simp only [φ, evalQF, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_lt_zero]
      rcases eq_or_lt_of_le ha with rfl | hpos
      · exact Or.inr (Or.inr hpa)
      · exact Or.inl hpos
    have hstep : ∀ x : R, 0 ≤ x → evalQF φ x → evalQF φ (x + 1) := by
      intro x _ hx
      simp only [φ, evalQF, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_lt_zero] at hx ⊢
      by_cases h1 : x + 1 < a
      · exact Or.inl h1
      · right
        push Not at h1
        by_cases h2 : b < x + 1
        · exact Or.inl h2
        · right
          push Not at h2
          rcases hx with hxa | hbx | hpx
          · have heq : x + 1 = a := by
              have := hdisc (a - x) (sub_pos.mpr hxa); linarith
            rw [heq]; exact hpa
          · linarith
          · have hxb : x < b := by linarith
            by_cases hxa : x < a
            · have heq : x + 1 = a := by
                have := hdisc (a - x) (sub_pos.mpr hxa); linarith
              rw [heq]; exact hpa
            · exact hnone x (le_of_not_gt hxa) hxb hpx
    exact absurd (hiopen φ hφ0 hstep b (le_trans ha hab)) (by
      simp only [φ, evalQF, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_lt_zero]
      push Not; exact ⟨hab, le_rfl, hpb⟩)
  refine ⟨?_, hbracket⟩
  -- HasEuclideanDivNat from hbracket on p(X) = d * X - y
  intro y hy d hd
  let p : Polynomial R := Polynomial.C (d : R) * Polynomial.X - Polynomial.C y
  have hp0 : p.eval 0 ≤ 0 := by simp [p, hy]
  have hpy1 : 0 < p.eval (y + 1) := by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_pos]
    have hd1 : (1 : R) ≤ (d : R) := by exact_mod_cast hd
    have hmul : 1 * (y + 1) ≤ (d : R) * (y + 1) := mul_le_mul_of_nonneg_right hd1 (by linarith)
    linarith
  obtain ⟨q, hq0, _, hq_le, hq1_gt⟩ := hbracket p 0 (y + 1) le_rfl (by linarith) hp0 hpy1
  simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    sub_nonpos, sub_pos] at hq_le hq1_gt
  have hrem_nn : 0 ≤ y - (d : R) * q := sub_nonneg.mpr hq_le
  have hrem_lt : y - (d : R) * q < (d : R) := by linarith
  -- By induction on d, any 0 ≤ z < (d : R) in a discretely ordered ring equals (r : R) for some r < d!
  have hnat : ∀ (n : ℕ) (z : R), 0 ≤ z → z < (n : R) → ∃ r : ℕ, r < n ∧ z = (r : R) := by
    intro n
    induction n with
    | zero => intro z hz hlt; simp at hlt; linarith
    | succ n ih =>
      intro z hz hlt
      by_cases hz0 : z = 0
      · exact ⟨0, Nat.succ_pos n, by simp [hz0]⟩
      · have hz1 : 1 ≤ z := hdisc z (lt_of_le_of_ne hz (Ne.symm hz0))
        have hlt' : z - 1 < (n : R) := by push_cast at hlt; linarith
        obtain ⟨r, hr, hzr⟩ := ih (z - 1) (sub_nonneg.mpr hz1) hlt'
        exact ⟨r + 1, Nat.succ_lt_succ hr, by push_cast; linarith⟩
  obtain ⟨r, hr, hreq⟩ := hnat d (y - (d : R) * q) hrem_nn hrem_lt
  exact ⟨q, hq0, r, hr, by linarith⟩

-- ============================================================
-- Part 4: Feasible presentation of standard arithmetic and transport invariance
-- ============================================================

private lemma bitLen_mono {a b : ℕ} (h : a ≤ b) : bitLen a ≤ bitLen b := by
  unfold bitLen
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    have h1 : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha).mp le_rfl
    have h2 : Nat.log2 a ≤ Nat.log2 b := (Nat.le_log2 hb).mpr (le_trans h1 h)
    omega

private lemma lt_two_pow_bitLen (n : ℕ) : n < 2 ^ bitLen n := by
  unfold bitLen
  by_cases h : n = 0
  · subst h; norm_num
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

private lemma bitLen_le_of_lt_two_pow {n k : ℕ} (hk : 1 ≤ k) (h : n < 2 ^ k) : bitLen n ≤ k := by
  unfold bitLen
  by_cases hn : n = 0
  · subst hn; simpa using hk
  · have hlt : Nat.log2 n < k := (Nat.log2_lt hn).mpr h
    omega

private lemma bitLen_add_le (a b : ℕ) : bitLen (a + b) ≤ bitLen a + bitLen b + 1 := by
  apply bitLen_le_of_lt_two_pow (by omega)
  have ha := lt_two_pow_bitLen a
  have hb := lt_two_pow_bitLen b
  have h1 : 2 ^ bitLen a ≤ 2 ^ (bitLen a + bitLen b) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have h2 : 2 ^ bitLen b ≤ 2 ^ (bitLen a + bitLen b) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  have h3 : 2 ^ (bitLen a + bitLen b + 1) = 2 ^ (bitLen a + bitLen b) + 2 ^ (bitLen a + bitLen b) := by
    rw [pow_succ]; omega
  omega

private lemma bitLen_mul_le (a b : ℕ) : bitLen (a * b) ≤ bitLen a + bitLen b + 1 := by
  apply bitLen_le_of_lt_two_pow (by omega)
  have ha := lt_two_pow_bitLen a
  have hb := lt_two_pow_bitLen b
  calc a * b < 2 ^ bitLen a * 2 ^ bitLen b := Nat.mul_lt_mul_of_lt_of_lt ha hb
    _ = 2 ^ (bitLen a + bitLen b) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (bitLen a + bitLen b + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)

private lemma part4a : ∃ P : ArithPresentation, IsFeasiblePresentation P ∧ IsPresentationOf P ℤ := by
  refine ⟨⟨(· + ·), (· * ·), (· < ·), 0, 1⟩, ?_, ?_⟩
  · refine ⟨⟨Primrec.nat_add, Primrec.nat_mul⟩, 1, 1, fun a b => ?_⟩
    simp only [one_mul, pow_one]
    exact ⟨bitLen_add_le a b, bitLen_mul_le a b⟩
  · refine ⟨⟨fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩, fun x => x.1.toNat,
      fun n => Int.toNat_natCast n, fun x => Subtype.ext (Int.toNat_of_nonneg x.2)⟩,
      rfl, rfl, fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩

private lemma part4b (R : Type) [CommRing R] [LinearOrder R] (P : ArithPresentation) (f : ℕ ≃ ℕ)
    (hP : IsPresentationOf P R) (hf : Primrec f) (hfs : Primrec f.symm) :
    (IsPrimrecPresentation P →
      IsPrimrecPresentation (transportPresentation P f) ∧
      IsPresentationOf (transportPresentation P f) R) ∧
    (IsFeasiblePresentation P →
      (∃ c d : ℕ, ∀ n : ℕ,
        bitLen (f n) ≤ c * (bitLen n + 1) ^ d ∧
        bitLen (f.symm n) ≤ c * (bitLen n + 1) ^ d) →
      IsFeasiblePresentation (transportPresentation P f) ∧
      IsPresentationOf (transportPresentation P f) R) := by
  have hpres : IsPresentationOf (transportPresentation P f) R := by
    rcases hP with ⟨e, hz, ho, hadd, hmul, hlt⟩
    refine ⟨f.symm.trans e, ?_, ?_, ?_, ?_, ?_⟩
    · simp [transportPresentation, hz]
    · simp [transportPresentation, ho]
    · intro a b; simp [transportPresentation, hadd]
    · intro a b; simp [transportPresentation, hmul]
    · intro a b; simp [transportPresentation, hlt]
  have hprim : IsPrimrecPresentation P → IsPrimrecPresentation (transportPresentation P f) := by
    rintro ⟨hadd, hmul⟩
    exact ⟨hf.comp (hadd.comp (hfs.comp Primrec.fst) (hfs.comp Primrec.snd)),
           hf.comp (hmul.comp (hfs.comp Primrec.fst) (hfs.comp Primrec.snd))⟩
  refine ⟨fun hp => ⟨hprim hp, hpres⟩, fun ⟨hp, c₀, d₀, hb₀⟩ ⟨c₁, d₁, hb₁⟩ => ⟨⟨hprim hp, ?_⟩, hpres⟩⟩
  -- Polynomial bitLen bound for `transportPresentation P f`
  let C := (c₁ + 1) * ((c₀ + 1) * (2 * (c₁ + 1) + 1) ^ d₀ + 1) ^ d₁
  let D := d₁ * d₀ * d₁ + d₁
  -- Even simpler: bound `bitLen (f (op (f.symm a) (f.symm b)))` uniformly!
  have hbound : ∀ (op : ℕ → ℕ → ℕ),
      (∀ x y, bitLen (op x y) ≤ c₀ * (bitLen x + bitLen y + 1) ^ d₀) →
      ∀ a b, bitLen (f (op (f.symm a) (f.symm b))) ≤
        (c₁ * ((c₀ * (2 * c₁ + 1) ^ d₀ + 1) ^ d₁)) * (bitLen a + bitLen b + 1) ^ (d₁ * d₀ * d₁) := by
    intro op hop a b
    set S := bitLen a + bitLen b + 1
    have hS1 : 1 ≤ S := by omega
    have hfa : bitLen (f.symm a) ≤ c₁ * S ^ d₁ :=
      le_trans (hb₁ a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hfb : bitLen (f.symm b) ≤ c₁ * S ^ d₁ :=
      le_trans (hb₁ b).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hsum : bitLen (f.symm a) + bitLen (f.symm b) + 1 ≤ (2 * c₁ + 1) * S ^ d₁ := by
      have h1 : 1 ≤ S ^ d₁ := Nat.one_le_pow _ _ hS1
      nlinarith
    have hop' : bitLen (op (f.symm a) (f.symm b)) + 1 ≤ (c₀ * (2 * c₁ + 1) ^ d₀ + 1) * (S ^ d₁) ^ d₀ := by
      have h1 := hop (f.symm a) (f.symm b)
      have h2 : (bitLen (f.symm a) + bitLen (f.symm b) + 1) ^ d₀ ≤ ((2 * c₁ + 1) * S ^ d₁) ^ d₀ :=
        Nat.pow_le_pow_left hsum d₀
      rw [mul_pow] at h2
      have h3 : 1 ≤ (S ^ d₁) ^ d₀ := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hS1)
      nlinarith
    calc bitLen (f (op (f.symm a) (f.symm b)))
        ≤ c₁ * (bitLen (op (f.symm a) (f.symm b)) + 1) ^ d₁ := (hb₁ _).1
      _ ≤ c₁ * ((c₀ * (2 * c₁ + 1) ^ d₀ + 1) * (S ^ d₁) ^ d₀) ^ d₁ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hop' d₁)
      _ = (c₁ * (c₀ * (2 * c₁ + 1) ^ d₀ + 1) ^ d₁) * (((S ^ d₁) ^ d₀) ^ d₁) := by rw [mul_pow, mul_assoc]
      _ = (c₁ * (c₀ * (2 * c₁ + 1) ^ d₀ + 1) ^ d₁) * S ^ (d₁ * d₀ * d₁) := by rw [← pow_mul, ← pow_mul]; ring
  exact ⟨c₁ * ((c₀ * (2 * c₁ + 1) ^ d₀ + 1) ^ d₁), d₁ * d₀ * d₁, fun a b =>
    ⟨hbound P.addM (fun x y => (hb₀ x y).1) a b, hbound P.mulM (fun x y => (hb₀ x y).2) a b⟩⟩

-- ============================================================
-- Shared Leading-Coefficient Order on `Polynomial R`
-- ============================================================

private structure LexPoly (R : Type*) [Semiring R] where
  val : Polynomial R

private lemma LexPoly.ext {R : Type*} [Semiring R] {a b : LexPoly R} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private noncomputable instance {R : Type*} [CommRing R] : CommRing (LexPoly R) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  mul a b := ⟨a.val * b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  npow n a := ⟨a.val ^ n⟩
  natCast n := ⟨(n : Polynomial R)⟩
  intCast n := ⟨(n : Polynomial R)⟩
  add_assoc a b c := LexPoly.ext (add_assoc _ _ _)
  zero_add a := LexPoly.ext (zero_add _)
  add_zero a := LexPoly.ext (add_zero _)
  nsmul_zero a := LexPoly.ext (zero_nsmul _)
  nsmul_succ n a := LexPoly.ext (succ_nsmul _ _)
  neg_add_cancel a := LexPoly.ext (neg_add_cancel _)
  zsmul_zero' a := LexPoly.ext (zero_zsmul _)
  zsmul_succ' n a := LexPoly.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := LexPoly.ext (SubNegMonoid.zsmul_neg' n a.val)
  add_comm a b := LexPoly.ext (add_comm _ _)
  left_distrib a b c := LexPoly.ext (left_distrib _ _ _)
  right_distrib a b c := LexPoly.ext (right_distrib _ _ _)
  zero_mul a := LexPoly.ext (zero_mul _)
  mul_zero a := LexPoly.ext (mul_zero _)
  mul_assoc a b c := LexPoly.ext (mul_assoc _ _ _)
  one_mul a := LexPoly.ext (one_mul _)
  mul_one a := LexPoly.ext (mul_one _)
  npow_zero a := LexPoly.ext (pow_zero _)
  npow_succ n a := LexPoly.ext (pow_succ _ _)
  mul_comm a b := LexPoly.ext (mul_comm _ _)
  natCast_zero := LexPoly.ext Nat.cast_zero
  natCast_succ n := LexPoly.ext (Nat.cast_succ n)
  intCast_ofNat n := LexPoly.ext (Int.cast_natCast n)
  intCast_negSucc n := LexPoly.ext (Int.cast_negSucc n)

@[simp] private lemma LexPoly.val_zero {R : Type*} [CommRing R] : (0 : LexPoly R).val = 0 := rfl
@[simp] private lemma LexPoly.val_one {R : Type*} [CommRing R] : (1 : LexPoly R).val = 1 := rfl
@[simp] private lemma LexPoly.val_add {R : Type*} [CommRing R] (a b : LexPoly R) : (a + b).val = a.val + b.val := rfl
@[simp] private lemma LexPoly.val_sub {R : Type*} [CommRing R] (a b : LexPoly R) : (a - b).val = a.val - b.val := rfl
@[simp] private lemma LexPoly.val_neg {R : Type*} [CommRing R] (a : LexPoly R) : (-a).val = -a.val := rfl
@[simp] private lemma LexPoly.val_mul {R : Type*} [CommRing R] (a b : LexPoly R) : (a * b).val = a.val * b.val := rfl
@[simp] private lemma LexPoly.val_pow {R : Type*} [CommRing R] (a : LexPoly R) (n : ℕ) : (a ^ n).val = a.val ^ n := rfl
@[simp] private lemma LexPoly.val_natCast {R : Type*} [CommRing R] (n : ℕ) : ((n : LexPoly R)).val = Polynomial.C (n : R) := by
  change (n : Polynomial R) = Polynomial.C (n : R); simp
@[simp] private lemma LexPoly.val_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : LexPoly R).val = Polynomial.C (OfNat.ofNat n : R) := by
  change ((n : LexPoly R)).val = _; exact LexPoly.val_natCast n

private lemma poly_pos_add {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : Polynomial R} (hp : 0 < p.leadingCoeff) (hq : 0 < q.leadingCoeff) :
    0 < (p + q).leadingCoeff := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  rcases lt_trichotomy p.natDegree q.natDegree with hlt | heq | hgt
  · rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt)]; exact hq
  · have hsum : p.leadingCoeff + q.leadingCoeff ≠ 0 := ne_of_gt (add_pos hp hq)
    rw [Polynomial.leadingCoeff_add_of_degree_eq (by rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hq0, heq]) hsum]
    exact add_pos hp hq
  · rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hgt)]; exact hp

private lemma poly_pos_mul {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : Polynomial R} (hp : 0 < p.leadingCoeff) (hq : 0 < q.leadingCoeff) :
    0 < (p * q).leadingCoeff := by
  rw [Polynomial.leadingCoeff_mul]
  exact mul_pos hp hq

private noncomputable instance {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    LinearOrder (LexPoly R) where
  lt a b := 0 < (b.val - a.val).leadingCoeff
  le a b := a = b ∨ 0 < (b.val - a.val).leadingCoeff
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · right
        have h : c.val - a.val = (c.val - b.val) + (b.val - a.val) := by ring
        rw [h]; exact poly_pos_add h2 h1
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exfalso
        have h := poly_pos_add h1 h2
        have h0 : (b.val - a.val) + (a.val - b.val) = 0 := by ring
        rw [h0, Polynomial.leadingCoeff_zero] at h
        exact lt_irrefl 0 h
  le_total a b := by
    by_cases h : a = b
    · exact Or.inl (Or.inl h)
    · have hne : b.val - a.val ≠ 0 := fun h0 => h (LexPoly.ext (sub_eq_zero.mp h0).symm)
      have hlc : (b.val - a.val).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      rcases lt_or_gt_of_ne hlc with hlt | hgt
      · right; right
        have hneg : a.val - b.val = -(b.val - a.val) := by ring
        rw [hneg, Polynomial.leadingCoeff_neg]; linarith
      · left; right; exact hgt
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · simp at h
      · have h3 := poly_pos_add h h2
        have h0 : (b.val - a.val) + (a.val - b.val) = 0 := by ring
        rw [h0, Polynomial.leadingCoeff_zero] at h3
        exact lt_irrefl 0 h3
    · rintro ⟨rfl | h1, h2⟩
      · exact (h2 (Or.inl rfl)).elim
      · exact h1
  toDecidableLE := Classical.decRel _

private instance {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsStrictOrderedRing (LexPoly R) where
  add_le_add_left a b hab c := by
    rcases hab with rfl | h
    · exact le_refl _
    · right
      have heq : (b + c).val - (a + c).val = b.val - a.val := by
        simp only [LexPoly.val_add]; ring
      rw [heq]; exact h
  le_of_add_le_add_left a b c h := by
    rcases h with heq | hlt
    · left; exact add_left_cancel heq
    · right
      have heq : c.val - b.val = (a + c).val - (a + b).val := by
        simp only [LexPoly.val_add]; ring
      rw [heq]; exact hlt
  mul_lt_mul_of_pos_left a ha b c hbc := by
    change 0 < (a.val - (0 : LexPoly R).val).leadingCoeff at ha
    rw [LexPoly.val_zero, sub_zero] at ha
    change 0 < ((a * c).val - (a * b).val).leadingCoeff
    have heq : (a * c).val - (a * b).val = a.val * (c.val - b.val) := by
      simp only [LexPoly.val_mul]; ring
    rw [heq]; exact poly_pos_mul ha hbc
  mul_lt_mul_of_pos_right a ha b c hbc := by
    change 0 < (a.val - (0 : LexPoly R).val).leadingCoeff at ha
    rw [LexPoly.val_zero, sub_zero] at ha
    change 0 < ((c * a).val - (b * a).val).leadingCoeff
    have heq : (c * a).val - (b * a).val = (c.val - b.val) * a.val := by
      simp only [LexPoly.val_mul]; ring
    rw [heq]; exact poly_pos_mul hbc ha
  zero_le_one := Or.inr (by
    change 0 < ((1 : LexPoly R).val - (0 : LexPoly R).val).leadingCoeff
    simp)
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (α := Polynomial R) (congrArg LexPoly.val h)⟩

private lemma lexPoly_pos_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : LexPoly R) : 0 < a ↔ 0 < a.val.leadingCoeff := by
  change 0 < (a.val - (0 : LexPoly R).val).leadingCoeff ↔ _
  rw [LexPoly.val_zero, sub_zero]

private lemma lexPoly_nonneg_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : LexPoly R) : 0 ≤ a ↔ a.val = 0 ∨ 0 < a.val.leadingCoeff := by
  change (0 : LexPoly R) = a ∨ 0 < (a.val - (0 : LexPoly R).val).leadingCoeff ↔ _
  rw [LexPoly.val_zero, sub_zero]
  constructor
  · rintro (rfl | h); exact Or.inl LexPoly.val_zero; exact Or.inr h
  · rintro (h | h); exact Or.inl (LexPoly.ext (by rw [LexPoly.val_zero, h])); exact Or.inr h

-- ============================================================
-- PART 3(b): `R₂ = { p : ℚ[X] // ∃ n : ℤ, p.coeff 0 = n }`
-- ============================================================

private def R2Subring : Subring (LexPoly ℚ) where
  carrier := { p | ∃ n : ℤ, p.val.coeff 0 = (n : ℚ) }
  zero_mem' := ⟨0, by rw [LexPoly.val_zero]; simp⟩
  one_mem' := ⟨1, by rw [LexPoly.val_one]; simp⟩
  add_mem' := by
    rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
    exact ⟨na + nb, by rw [LexPoly.val_add, Polynomial.coeff_add, ha, hb]; push_cast; rfl⟩
  neg_mem' := by
    rintro a ⟨na, ha⟩
    exact ⟨-na, by rw [LexPoly.val_neg, Polynomial.coeff_neg, ha]; push_cast; rfl⟩
  mul_mem' := by
    rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
    exact ⟨na * nb, by rw [LexPoly.val_mul, Polynomial.mul_coeff_zero, ha, hb]; push_cast; rfl⟩

private instance : IsStrictOrderedRing R2Subring where
  add_le_add_left _ _ h c := add_le_add_left (α := LexPoly ℚ) h c
  le_of_add_le_add_left _ _ _ h := le_of_add_le_add_left (α := LexPoly ℚ) h
  zero_le_one := zero_le_one (α := LexPoly ℚ)
  mul_lt_mul_of_pos_left _ ha _ _ hbc := mul_lt_mul_of_pos_left (α := LexPoly ℚ) hbc ha
  mul_lt_mul_of_pos_right _ ha _ _ hbc := mul_lt_mul_of_pos_right (α := LexPoly ℚ) hbc ha
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (α := LexPoly ℚ) (congrArg Subtype.val h)⟩

@[simp] private lemma r2_val_zero : ((0 : R2Subring) : LexPoly ℚ).val = 0 := by simp
@[simp] private lemma r2_val_one : ((1 : R2Subring) : LexPoly ℚ).val = 1 := by simp
@[simp] private lemma r2_val_add (a b : R2Subring) : ((a + b : R2Subring) : LexPoly ℚ).val = a.1.val + b.1.val := by simp
@[simp] private lemma r2_val_sub (a b : R2Subring) : ((a - b : R2Subring) : LexPoly ℚ).val = a.1.val - b.1.val := by simp
@[simp] private lemma r2_val_mul (a b : R2Subring) : ((a * b : R2Subring) : LexPoly ℚ).val = a.1.val * b.1.val := by simp
@[simp] private lemma r2_val_pow (a : R2Subring) (n : ℕ) : ((a ^ n : R2Subring) : LexPoly ℚ).val = a.1.val ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, r2_val_mul, ih, pow_succ]
@[simp] private lemma r2_val_natCast (n : ℕ) : ((n : R2Subring) : LexPoly ℚ).val = Polynomial.C (n : ℚ) := by
  induction n with | zero => simp | succ n ih => rw [Nat.cast_succ, r2_val_add, ih, r2_val_one, Nat.cast_succ, Polynomial.C_add, Polynomial.C_1]
@[simp] private lemma r2_val_two : ((2 : R2Subring) : LexPoly ℚ).val = Polynomial.C (2 : ℚ) := by
  have : (2 : R2Subring) = 1 + 1 := one_add_one_eq_two.symm
  rw [this, r2_val_add, r2_val_one]
  simp [Polynomial.C_ofNat]; ring

private lemma r2_lt_of_pos {a b : R2Subring} (h : 0 < (b - a).1.val.leadingCoeff) : a < b := by
  rw [r2_val_sub] at h; exact h

private lemma part3b :
    ∃ (R₂ : Type) (_ : CommRing R₂) (_ : LinearOrder R₂) (_ : IsStrictOrderedRing R₂),
      IsDiscretelyOrderedRing R₂ ∧ IsNonstandardRing R₂ ∧
      HasEuclideanDivNat R₂ ∧ ¬ SatisfiesIOpen R₂ := by
  refine ⟨R2Subring, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · -- IsDiscretelyOrderedRing R2Subring
    rintro ⟨a, n, hn⟩ ha
    have ha' : 0 < a.val.leadingCoeff := (lexPoly_pos_iff a).mp ha
    by_cases hd : a.val.natDegree = 0
    · have hlc : a.val.leadingCoeff = (n : ℚ) := by
        rw [Polynomial.leadingCoeff, hd, hn]
      rw [hlc] at ha'
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast ha')
      have ha_eq : a.val = Polynomial.C (n : ℚ) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hn]
      by_cases hn_eq : n = 1
      · subst hn_eq; left; apply LexPoly.ext; simp [ha_eq]
      · right
        change 0 < (a.val - ((1 : R2Subring) : LexPoly ℚ).val).leadingCoeff
        rw [r2_val_one, ha_eq, show Polynomial.C (n : ℚ) - 1 = Polynomial.C ((n - 1 : ℤ) : ℚ) by push_cast; simp]
        rw [Polynomial.leadingCoeff_C]
        have : (0 : ℤ) < n - 1 := by omega
        exact_mod_cast this
    · right
      change 0 < (a.val - ((1 : R2Subring) : LexPoly ℚ).val).leadingCoeff
      rw [r2_val_one]
      have hlt : (1 : Polynomial ℚ).degree < a.val.degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree (fun h => by rw [h] at ha'; simp at ha')]
        exact_mod_cast Nat.pos_of_ne_zero hd
      rw [sub_eq_add_neg (a := a.val) (b := (1 : Polynomial ℚ)), add_comm, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt)]
      exact ha'
  · -- IsNonstandardRing R2Subring
    refine ⟨⟨⟨Polynomial.X⟩, 0, by simp⟩, fun n => ?_⟩
    change 0 < (Polynomial.X - ((n : R2Subring) : LexPoly ℚ).val).leadingCoeff
    rw [r2_val_natCast]
    have hlt : (Polynomial.C (n : ℚ)).degree < (Polynomial.X : Polynomial ℚ).degree := by
      rw [Polynomial.degree_X]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt)]
    simp
  · -- HasEuclideanDivNat R2Subring
    rintro ⟨y, n, hn⟩ hy d hd
    have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
    have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
    let r : ℕ := (n % (d : ℤ)).toNat
    have hr_lt : r < d := by
      have h1 : 0 ≤ n % (d : ℤ) := Int.emod_nonneg n (ne_of_gt hd_pos)
      have h2 : n % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos n hd_pos
      omega
    have hr_eq : (r : ℤ) = n % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n (ne_of_gt hd_pos))
    let q0 : ℤ := n / (d : ℤ)
    have hdiv : n = (d : ℤ) * q0 + (r : ℤ) := by
      rw [hr_eq]; exact (Int.mul_ediv_add_emod n (d : ℤ)).symm
    let qpoly : Polynomial ℚ := (y.val - Polynomial.C (r : ℚ)) * Polynomial.C ((d : ℚ)⁻¹)
    have hq_mem : (⟨qpoly⟩ : LexPoly ℚ) ∈ R2Subring := by
      refine ⟨q0, ?_⟩
      change qpoly.coeff 0 = (q0 : ℚ)
      dsimp only [qpoly]
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero, hn]
      have hdiv_q : (n : ℚ) - (r : ℚ) = (d : ℚ) * (q0 : ℚ) := by exact_mod_cast (show n - (r : ℤ) = (d : ℤ) * q0 by omega)
      rw [hdiv_q, mul_assoc, mul_comm (q0 : ℚ), ← mul_assoc, mul_inv_cancel₀ hd_q, one_mul]
    have hy_eq : (⟨y, n, hn⟩ : R2Subring) = (d : R2Subring) * ⟨⟨qpoly⟩, hq_mem⟩ + (r : R2Subring) := by
      apply Subtype.ext; apply LexPoly.ext
      rw [r2_val_add, r2_val_mul, r2_val_natCast, r2_val_natCast]
      dsimp only [qpoly]
      rw [mul_left_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hd_q, Polynomial.C_1, mul_one, sub_add_cancel]
    have hq_nonneg : (0 : R2Subring) ≤ ⟨⟨qpoly⟩, hq_mem⟩ := by
      rcases (lexPoly_nonneg_iff y).mp hy with hy0 | hypos
      · have hn0 : n = 0 := by
          have : (n : ℚ) = 0 := by rw [← hn, hy0, Polynomial.coeff_zero]
          exact_mod_cast this
        have hr0 : r = 0 := by simp [r, hn0]
        have hq0 : qpoly = 0 := by simp [qpoly, hy0, hr0]
        left; apply LexPoly.ext; simp [hq0]
      · by_cases hdeg : y.val.natDegree = 0
        · have hlc : y.val.leadingCoeff = (n : ℚ) := by rw [Polynomial.leadingCoeff, hdeg, hn]
          rw [hlc] at hypos
          have hn_pos : (0 : ℤ) < n := by exact_mod_cast hypos
          have hq0_nn : 0 ≤ q0 := Int.ediv_nonneg hn_pos.le hd_pos.le
          have hq_eq : qpoly = Polynomial.C (q0 : ℚ) := by
            have hy_c : y.val = Polynomial.C (n : ℚ) := by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hn]
            dsimp only [qpoly]
            rw [hy_c, ← Polynomial.C_sub, ← Polynomial.C_mul]
            congr 1
            have hdiv_q : (n : ℚ) - (r : ℚ) = (d : ℚ) * (q0 : ℚ) := by exact_mod_cast (show n - (r : ℤ) = (d : ℤ) * q0 by omega)
            rw [hdiv_q, mul_assoc, mul_comm (q0 : ℚ), ← mul_assoc, mul_inv_cancel₀ hd_q, one_mul]
          by_cases hq0_z : q0 = 0
          · left; apply LexPoly.ext; simp [hq_eq, hq0_z]
          · right; change 0 < (qpoly - ((0 : R2Subring) : LexPoly ℚ).val).leadingCoeff
            rw [r2_val_zero, sub_zero, hq_eq, Polynomial.leadingCoeff_C]
            exact_mod_cast lt_of_le_of_ne hq0_nn (Ne.symm hq0_z)
        · right; change 0 < (qpoly - ((0 : R2Subring) : LexPoly ℚ).val).leadingCoeff; rw [r2_val_zero, sub_zero]
          have hlt : (Polynomial.C (r : ℚ)).degree < y.val.degree := by
            rw [Polynomial.degree_eq_natDegree (p := y.val) (fun h => by rw [h] at hypos; simp at hypos)]
            exact lt_of_le_of_lt Polynomial.degree_C_le (show (0 : WithBot ℕ) < (y.val.natDegree : WithBot ℕ) by exact_mod_cast Nat.pos_of_ne_zero hdeg)
          dsimp only [qpoly]
          rw [Polynomial.leadingCoeff_mul, sub_eq_add_neg, add_comm,
              Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt), Polynomial.leadingCoeff_C]
          exact mul_pos hypos (inv_pos.mpr (Nat.cast_pos.mpr hd))
    exact ⟨⟨⟨qpoly⟩, hq_mem⟩, hq_nonneg, r, hr_lt, hy_eq⟩
  · -- ¬ SatisfiesIOpen R2Subring
    intro hiopen
    have hdisc : IsDiscretelyOrderedRing R2Subring := by
      rintro ⟨a, n, hn⟩ ha
      have ha' : 0 < a.val.leadingCoeff := (lexPoly_pos_iff a).mp ha
      by_cases hd : a.val.natDegree = 0
      · have hlc : a.val.leadingCoeff = (n : ℚ) := by rw [Polynomial.leadingCoeff, hd, hn]
        rw [hlc] at ha'
        have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast ha')
        have ha_eq : a.val = Polynomial.C (n : ℚ) := by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hn]
        by_cases hn_eq : n = 1
        · subst hn_eq; left; apply LexPoly.ext; simp [ha_eq]
        · right; change 0 < (a.val - ((1 : R2Subring) : LexPoly ℚ).val).leadingCoeff
          simp only [Subring.coe_one, LexPoly.val_one]
          rw [ha_eq, show Polynomial.C (n : ℚ) - 1 = Polynomial.C ((n - 1 : ℤ) : ℚ) by push_cast; simp,
              Polynomial.leadingCoeff_C]
          exact_mod_cast (show (0 : ℤ) < n - 1 by omega)
      · right; change 0 < (a.val - ((1 : R2Subring) : LexPoly ℚ).val).leadingCoeff
        simp only [Subring.coe_one, LexPoly.val_one]
        have hlt : (1 : Polynomial ℚ).degree < a.val.degree := by
          rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree (fun h => by rw [h] at ha'; simp at ha')]
          exact_mod_cast Nat.pos_of_ne_zero hd
        rw [sub_eq_add_neg (a := a.val) (b := (1 : Polynomial ℚ)), add_comm, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt)]
        exact ha'
    have hbr := (part2 R2Subring hdisc hiopen).2
    let t : R2Subring := ⟨⟨(Polynomial.X : Polynomial ℚ)⟩, 0, by simp⟩
    let p : Polynomial R2Subring := Polynomial.X ^ 2 - Polynomial.C (2 * t ^ 2)
    have ht_pos : (0 : R2Subring) < t := by
      change 0 < (t.1.val - ((0 : R2Subring) : LexPoly ℚ).val).leadingCoeff
      simp [t]
    have hp0 : p.eval 0 ≤ 0 := by
      simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        zero_pow (by norm_num : 2 ≠ 0), zero_sub]
      have : (0 : R2Subring) ≤ 2 * t ^ 2 := by positivity
      linarith
    have hp2t : 0 < p.eval (2 * t) := by
      simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have heq : (2 * t) ^ 2 - 2 * t ^ 2 = 2 * t ^ 2 := by ring
      rw [heq]; positivity
    rcases hbr p 0 (2 * t) le_rfl (by linarith) hp0 hp2t with ⟨r, hr0, hrt, hle, hgt⟩
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hle hgt
    have hr_sq_le : r ^ 2 ≤ 2 * t ^ 2 := sub_nonpos.mp hle
    have hr1_sq_gt : 2 * t ^ 2 < (r + 1) ^ 2 := sub_pos.mp hgt
    -- `r.1.val` has `natDegree ≤ 1` since `0 ≤ r < 2 * t`
    have hdeg_le : r.1.val.natDegree ≤ 1 := by
      by_contra hdeg
      push Not at hdeg
      have h1 : (2 * t).1.val = Polynomial.C (2 : ℚ) * Polynomial.X := by
        rw [r2_val_mul, r2_val_two]
      have hlt_deg : (2 * t).1.val.degree < r.1.val.degree := by
        have hpos : 0 < r.1.val.leadingCoeff := by
          rcases (lexPoly_nonneg_iff r.1).mp hr0 with h0 | hpos
          · simp [h0] at hdeg
          · exact hpos
        rw [h1, Polynomial.degree_eq_natDegree (p := r.1.val) (fun h => by rw [h] at hpos; simp at hpos)]
        have hd1 : (Polynomial.C (2 : ℚ) * Polynomial.X).degree ≤ (1 : WithBot ℕ) := by
          calc (Polynomial.C (2 : ℚ) * Polynomial.X).degree ≤ (Polynomial.C (2 : ℚ)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
            _ = 1 := zero_add 1
        have hd2 : (1 : WithBot ℕ) < (r.1.val.natDegree : WithBot ℕ) := by exact_mod_cast hdeg
        exact lt_of_le_of_lt hd1 hd2
      have hgt2t : 2 * t < r := by
        change 0 < (r.1.val - (2 * t).1.val).leadingCoeff
        rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt_deg)]
        rcases (lexPoly_nonneg_iff r.1).mp hr0 with h0 | hpos
        · simp [h0] at hdeg
        · exact hpos
      linarith
    -- Write `r.1.val = C c0 + C c1 * X`
    let c0 : ℚ := r.1.val.coeff 0
    let c1 : ℚ := r.1.val.coeff 1
    have hr_eq : r.1.val = Polynomial.C c0 + Polynomial.C c1 * Polynomial.X := by
      ext k
      rcases k with _ | _ | k
      · simp [c0]
      · simp [c1]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Nat.add_eq_zero_iff]
        have hk : r.1.val.natDegree < k + 1 + 1 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    have hc1_sq_le : c1 ^ 2 ≤ 2 := by
      by_contra hgt2
      push Not at hgt2
      have hdiff : (r ^ 2 - 2 * t ^ 2).1.val =
          Polynomial.C (c1 ^ 2 - 2) * Polynomial.X ^ 2 + Polynomial.C (2 * c0 * c1) * Polynomial.X + Polynomial.C (c0 ^ 2) := by
        have h1 : (r ^ 2 - 2 * t ^ 2).1.val = r.1.val ^ 2 - Polynomial.C (2 : ℚ) * Polynomial.X ^ 2 := by
          rw [r2_val_sub, r2_val_pow, r2_val_mul, r2_val_two, r2_val_pow]
        rw [h1, hr_eq]
        simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
        ring
      have hpos : 0 < (r ^ 2 - 2 * t ^ 2).1.val.leadingCoeff := by
        rw [hdiff]
        have hlt : (Polynomial.C (2 * c0 * c1) * Polynomial.X + Polynomial.C (c0 ^ 2)).degree <
            (Polynomial.C (c1 ^ 2 - 2) * Polynomial.X ^ 2).degree := by
          rw [Polynomial.degree_C_mul_X_pow 2 (sub_ne_zero.mpr (ne_of_gt hgt2))]
          calc (Polynomial.C (2 * c0 * c1) * Polynomial.X + Polynomial.C (c0 ^ 2)).degree
              ≤ max (Polynomial.C (2 * c0 * c1) * Polynomial.X).degree (Polynomial.C (c0 ^ 2)).degree := Polynomial.degree_add_le _ _
            _ ≤ 1 := max_le (le_trans (Polynomial.degree_mul_le _ _) (by rw [Polynomial.degree_X]; exact le_trans (add_le_add Polynomial.degree_C_le le_rfl) (by decide)))
                (le_trans Polynomial.degree_C_le (by decide))
            _ < 2 := by decide
        rw [add_assoc, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt,
            Polynomial.leadingCoeff_C_mul_X_pow]
        linarith
      have hgt' : 2 * t ^ 2 < r ^ 2 := r2_lt_of_pos hpos
      linarith
    have hc1_sq_ge : 2 ≤ c1 ^ 2 := by
      by_contra hlt2
      push Not at hlt2
      have hdiff : (2 * t ^ 2 - (r + 1) ^ 2).1.val =
          Polynomial.C (2 - c1 ^ 2) * Polynomial.X ^ 2 + Polynomial.C (-2 * (c0 + 1) * c1) * Polynomial.X + Polynomial.C (-(c0 + 1) ^ 2) := by
        have h1 : (2 * t ^ 2 - (r + 1) ^ 2).1.val = Polynomial.C (2 : ℚ) * Polynomial.X ^ 2 - (r.1.val + 1) ^ 2 := by
          rw [r2_val_sub, r2_val_mul, r2_val_two, r2_val_pow, r2_val_pow, r2_val_add, r2_val_one]
        rw [h1, hr_eq]
        simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_ofNat, Polynomial.C_1]
        ring
      have hpos : 0 < (2 * t ^ 2 - (r + 1) ^ 2).1.val.leadingCoeff := by
        rw [hdiff]
        have hlt : (Polynomial.C (-2 * (c0 + 1) * c1) * Polynomial.X + Polynomial.C (-(c0 + 1) ^ 2)).degree <
            (Polynomial.C (2 - c1 ^ 2) * Polynomial.X ^ 2).degree := by
          rw [Polynomial.degree_C_mul_X_pow 2 (sub_ne_zero.mpr (ne_of_gt hlt2))]
          calc (Polynomial.C (-2 * (c0 + 1) * c1) * Polynomial.X + Polynomial.C (-(c0 + 1) ^ 2)).degree
              ≤ max (Polynomial.C (-2 * (c0 + 1) * c1) * Polynomial.X).degree (Polynomial.C (-(c0 + 1) ^ 2)).degree := Polynomial.degree_add_le _ _
            _ ≤ 1 := max_le (le_trans (Polynomial.degree_mul_le _ _) (by rw [Polynomial.degree_X]; exact le_trans (add_le_add Polynomial.degree_C_le le_rfl) (by decide)))
                (le_trans Polynomial.degree_C_le (by decide))
            _ < 2 := by decide
        rw [add_assoc, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt,
            Polynomial.leadingCoeff_C_mul_X_pow]
        linarith
      have hgt' : (r + 1) ^ 2 < 2 * t ^ 2 := r2_lt_of_pos hpos
      linarith
    have hc1_sq : c1 ^ 2 = 2 := le_antisymm hc1_sq_le hc1_sq_ge
    -- No rational `c1` satisfies `c1^2 = 2`
    have hnum : (c1.num : ℚ) ^ 2 = 2 * (c1.den : ℚ) ^ 2 := by
      have hmul := congrArg (fun x : ℚ => x * (c1.den : ℚ) ^ 2) hc1_sq
      have hden0 : (c1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c1.den_nz
      have hrat : c1 * (c1.den : ℚ) = (c1.num : ℚ) := Rat.mul_den_eq_num c1
      calc (c1.num : ℚ) ^ 2 = (c1 * (c1.den : ℚ)) ^ 2 := by rw [hrat]
        _ = c1 ^ 2 * (c1.den : ℚ) ^ 2 := mul_pow _ _ 2
        _ = 2 * (c1.den : ℚ) ^ 2 := hmul
    have hint : c1.num ^ 2 = 2 * (c1.den : ℤ) ^ 2 := by exact_mod_cast hnum
    have hnat : c1.num.natAbs ^ 2 = 2 * c1.den ^ 2 := by
      have h1 : ((c1.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * c1.den ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; exact hint
      exact_mod_cast h1
    have h2dvd_num : 2 ∣ c1.num.natAbs := by
      by_contra h
      have hmod : c1.num.natAbs % 2 = 1 := by omega
      have : c1.num.natAbs ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hmod]
      omega
    rcases h2dvd_num with ⟨k, hk⟩
    have h2dvd_den : 2 ∣ c1.den := by
      have h1 : 2 * c1.den ^ 2 = 4 * k ^ 2 := by rw [← hnat, hk]; ring
      have h2 : c1.den ^ 2 = 2 * k ^ 2 := by omega
      by_contra h
      have hmod : c1.den % 2 = 1 := by omega
      have : c1.den ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hmod]
      omega
    have hcop : Nat.Coprime c1.num.natAbs c1.den := c1.reduced
    have h2dvd1 : 2 ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd ⟨k, hk⟩ h2dvd_den
    omega

-- ============================================================
-- PART 3(a): `R₁ = LexPoly ℤ` with Primitive Recursive Presentation
-- ============================================================

private def zEnc (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

private def zDec (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 + 1 : ℕ) : ℤ))

private lemma zDec_zEnc (z : ℤ) : zDec (zEnc z) = z := by
  unfold zEnc zDec
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · omega

private lemma zEnc_zDec (n : ℕ) : zEnc (zDec n) = n := by
  unfold zEnc zDec
  split_ifs with h1 h2 h3 <;> omega

private def zAddN (a b : ℕ) : ℕ :=
  if a % 2 = 0 then
    if b % 2 = 0 then 2 * (a / 2 + b / 2)
    else if b / 2 + 1 ≤ a / 2 then 2 * (a / 2 - (b / 2 + 1))
    else 2 * (b / 2 + 1 - a / 2) - 1
  else
    if b % 2 = 0 then
      if a / 2 + 1 ≤ b / 2 then 2 * (b / 2 - (a / 2 + 1))
      else 2 * (a / 2 + 1 - b / 2) - 1
    else 2 * (a / 2 + 1 + (b / 2 + 1)) - 1

private lemma zAddN_eq (a b : ℕ) : zAddN a b = zEnc (zDec a + zDec b) := by
  unfold zAddN zEnc zDec
  split_ifs <;> omega

private def zMulN (a b : ℕ) : ℕ :=
  if a % 2 = 0 then
    if b % 2 = 0 then 2 * (a / 2 * (b / 2))
    else if a / 2 = 0 then 0 else 2 * (a / 2 * (b / 2 + 1)) - 1
  else
    if b % 2 = 0 then
      if b / 2 = 0 then 0 else 2 * ((a / 2 + 1) * (b / 2)) - 1
    else 2 * ((a / 2 + 1) * (b / 2 + 1))

private lemma zMulN_eq (a b : ℕ) : zMulN a b = zEnc (zDec a * zDec b) := by
  unfold zMulN zEnc zDec
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  all_goals
    have hmul : ∀ m n : ℕ, ((m : ℤ) * (n : ℤ)) = ((m * n : ℕ) : ℤ) := fun m n => by push_cast; ring
    have hneg : ∀ m n : ℕ, (-(m : ℤ) * (n : ℤ)) = -((m * n : ℕ) : ℤ) := fun m n => by push_cast; ring
    have hneg2 : ∀ m n : ℕ, ((m : ℤ) * -(n : ℤ)) = -((m * n : ℕ) : ℤ) := fun m n => by push_cast; ring
    have hneg3 : ∀ m n : ℕ, (-(m : ℤ) * -(n : ℤ)) = ((m * n : ℕ) : ℤ) := fun m n => by push_cast; ring
    simp only [hmul, hneg, hneg2, hneg3, neg_neg, Int.toNat_natCast] at *
    try omega
    try nlinarith
    try (exfalso; apply h5; rw [h4]; simp)
    try (exfalso; apply h9; rw [h8]; simp)

private lemma primrec₂_zAddN : Primrec₂ zAddN := by
  unfold zAddN
  have hmod2 : Primrec (fun n : ℕ => n % 2) := Primrec.nat_mod.comp Primrec.id (Primrec.const 2)
  have hdiv2 : Primrec (fun n : ℕ => n / 2) := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  have ha : Primrec (fun p : ℕ × ℕ => p.1 / 2) := hdiv2.comp Primrec.fst
  have hb : Primrec (fun p : ℕ × ℕ => p.2 / 2) := hdiv2.comp Primrec.snd
  have ha1 : Primrec (fun p : ℕ × ℕ => p.1 / 2 + 1) := Primrec.nat_add.comp ha (Primrec.const 1)
  have hb1 : Primrec (fun p : ℕ × ℕ => p.2 / 2 + 1) := Primrec.nat_add.comp hb (Primrec.const 1)
  have hm2 : Primrec (fun n : ℕ => 2 * n) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have hs1 : Primrec (fun n : ℕ => n - 1) := Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  exact Primrec.ite (PrimrecRel.comp Primrec.eq (hmod2.comp Primrec.fst) (Primrec.const 0))
    (Primrec.ite (PrimrecRel.comp Primrec.eq (hmod2.comp Primrec.snd) (Primrec.const 0))
      (hm2.comp (Primrec.nat_add.comp ha hb))
      (Primrec.ite (PrimrecRel.comp Primrec.nat_le hb1 ha)
        (hm2.comp (Primrec.nat_sub.comp ha hb1))
        (hs1.comp (hm2.comp (Primrec.nat_sub.comp hb1 ha)))))
    (Primrec.ite (PrimrecRel.comp Primrec.eq (hmod2.comp Primrec.snd) (Primrec.const 0))
      (Primrec.ite (PrimrecRel.comp Primrec.nat_le ha1 hb)
        (hm2.comp (Primrec.nat_sub.comp hb ha1))
        (hs1.comp (hm2.comp (Primrec.nat_sub.comp ha1 hb))))
      (hs1.comp (hm2.comp (Primrec.nat_add.comp ha1 hb1))))

private lemma primrec₂_zMulN : Primrec₂ zMulN := by
  unfold zMulN
  have hmod2 : Primrec (fun n : ℕ => n % 2) := Primrec.nat_mod.comp Primrec.id (Primrec.const 2)
  have hdiv2 : Primrec (fun n : ℕ => n / 2) := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  have ha : Primrec (fun p : ℕ × ℕ => p.1 / 2) := hdiv2.comp Primrec.fst
  have hb : Primrec (fun p : ℕ × ℕ => p.2 / 2) := hdiv2.comp Primrec.snd
  have ha1 : Primrec (fun p : ℕ × ℕ => p.1 / 2 + 1) := Primrec.nat_add.comp ha (Primrec.const 1)
  have hb1 : Primrec (fun p : ℕ × ℕ => p.2 / 2 + 1) := Primrec.nat_add.comp hb (Primrec.const 1)
  have hm2 : Primrec (fun n : ℕ => 2 * n) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have hs1 : Primrec (fun n : ℕ => n - 1) := Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  exact Primrec.ite (PrimrecRel.comp Primrec.eq (hmod2.comp Primrec.fst) (Primrec.const 0))
    (Primrec.ite (PrimrecRel.comp Primrec.eq (hmod2.comp Primrec.snd) (Primrec.const 0))
      (hm2.comp (Primrec.nat_mul.comp ha hb))
      (Primrec.ite (PrimrecRel.comp Primrec.eq ha (Primrec.const 0))
        (Primrec.const 0)
        (hs1.comp (hm2.comp (Primrec.nat_mul.comp ha hb1)))))
    (Primrec.ite (PrimrecRel.comp Primrec.eq (hmod2.comp Primrec.snd) (Primrec.const 0))
      (Primrec.ite (PrimrecRel.comp Primrec.eq hb (Primrec.const 0))
        (Primrec.const 0)
        (hs1.comp (hm2.comp (Primrec.nat_mul.comp ha1 hb))))
      (hm2.comp (Primrec.nat_mul.comp ha1 hb1)))

private def tailStep (n : ℕ) : ℕ :=
  if n = 0 then 0 else (Nat.unpair (n - 1)).2

private def tailN (a : ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => tailStep (tailN a i)

private def coeffCode (a i : ℕ) : ℕ :=
  let m := tailN a i
  if m = 0 then 0
  else
    let p := Nat.unpair (m - 1)
    if p.2 = 0 then 2 * (p.1 + 1) else p.1

private def degLoop (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if tailN a (i + 1) = 0 then degLoop a i else i + 1

private def degM (a : ℕ) : ℕ := degLoop a a

private def packLoop (f : ℕ → ℕ) (d : ℕ) : ℕ → ℕ
  | 0 => Nat.pair (f d / 2 - 1) 0 + 1
  | j + 1 => Nat.pair (f (d - (j + 1))) (packLoop f d j) + 1

private def packPoly (f : ℕ → ℕ) (d : ℕ) : ℕ := packLoop f d d

private def convLoop (a b k : ℕ) : ℕ → ℕ
  | 0 => zMulN (coeffCode a 0) (coeffCode b k)
  | i + 1 => zAddN (convLoop a b k i) (zMulN (coeffCode a (i + 1)) (coeffCode b (k - (i + 1))))

private def convCoeff (a b k : ℕ) : ℕ := convLoop a b k k

private def polyAddM (a b : ℕ) : ℕ :=
  if a = 0 then b
  else if b = 0 then a
  else packPoly (fun i => zAddN (coeffCode a i) (coeffCode b i)) (max (degM a) (degM b))

private def polyMulM (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0
  else packPoly (fun k => convCoeff a b k) (degM a + degM b)

private lemma primrec_tailStep : Primrec tailStep := by
  unfold tailStep
  exact Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const 0))
    (Primrec.const 0)
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))))

private lemma primrec₂_tailN : Primrec₂ tailN := by
  have hg : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => tailStep p.2) :=
    primrec_tailStep.comp (Primrec.snd.comp Primrec.snd)
  have h : Primrec₂ (fun (a : ℕ) (i : ℕ) => i.rec (motive := fun _ => ℕ) a fun _ acc => tailStep acc) :=
    Primrec.nat_rec Primrec.id hg
  exact h.of_eq (fun a i => by induction i with | zero => rfl | succ i ih => simp [tailN, ih])

private lemma primrec₂_coeffCode : Primrec₂ coeffCode := by
  unfold coeffCode
  have hm : Primrec (fun p : ℕ × ℕ => tailN p.1 p.2) := primrec₂_tailN
  have hu : Primrec (fun p : ℕ × ℕ => Nat.unpair (tailN p.1 p.2 - 1)) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp hm (Primrec.const 1))
  exact Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 0))
    (Primrec.const 0)
    (Primrec.ite (PrimrecRel.comp Primrec.eq (Primrec.snd.comp hu) (Primrec.const 0))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp (Primrec.fst.comp hu) (Primrec.const 1)))
      (Primrec.fst.comp hu))

private lemma primrec_degM : Primrec degM := by
  have hloop : Primrec₂ degLoop := by
    have hg : Primrec₂ (fun (a : ℕ) (p : ℕ × ℕ) => if tailN a (p.1 + 1) = 0 then p.2 else p.1 + 1) :=
      Primrec.ite (PrimrecRel.comp Primrec.eq
          (primrec₂_tailN.comp Primrec.fst (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
          (Primrec.const 0))
        (Primrec.snd.comp Primrec.snd)
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
    have h : Primrec₂ (fun (a : ℕ) (i : ℕ) =>
        i.rec (motive := fun _ => ℕ) 0 fun k acc => if tailN a (k + 1) = 0 then acc else k + 1) :=
      Primrec.nat_rec (Primrec.const 0) hg
    exact h.of_eq (fun a i => by induction i with | zero => rfl | succ i ih => simp [degLoop, ih])
  exact hloop.comp Primrec.id Primrec.id

private lemma primrec₂_nat_pair : Primrec₂ Nat.pair :=
  Primrec.encode (α := ℕ × ℕ)

private lemma primrec_packPoly {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} {d : α → ℕ}
    (hf : Primrec₂ f) (hd : Primrec d) : Primrec (fun x => packPoly (f x) (d x)) := by
  have hloop : Primrec₂ (fun (x : α) (j : ℕ) => packLoop (f x) (d x) j) := by
    have hg : Primrec₂ (fun (x : α) (p : ℕ × ℕ) => Nat.pair (f x (d x - (p.1 + 1))) p.2 + 1) :=
      Primrec.nat_add.comp (primrec₂_nat_pair.comp
        (hf.comp Primrec.fst (Primrec.nat_sub.comp (hd.comp Primrec.fst)
          (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))))
        (Primrec.snd.comp Primrec.snd)) (Primrec.const 1)
    have h : Primrec₂ (fun (x : α) (j : ℕ) =>
        j.rec (motive := fun _ => ℕ) (Nat.pair (f x (d x) / 2 - 1) 0 + 1)
          fun k acc => Nat.pair (f x (d x - (k + 1))) acc + 1) :=
      Primrec.nat_rec
        (Primrec.nat_add.comp (primrec₂_nat_pair.comp
          (Primrec.nat_sub.comp (Primrec.nat_div.comp (hf.comp Primrec.id hd) (Primrec.const 2)) (Primrec.const 1))
          (Primrec.const 0)) (Primrec.const 1))
        hg
    exact h.of_eq (fun x j => by induction j with | zero => rfl | succ j ih => simp [packLoop, ih])
  exact hloop.comp Primrec.id hd

private lemma primrec₂_polyAddM : Primrec₂ polyAddM := by
  unfold polyAddM
  have hf : Primrec₂ (fun (p : ℕ × ℕ) (i : ℕ) => zAddN (coeffCode p.1 i) (coeffCode p.2 i)) :=
    primrec₂_zAddN.comp (primrec₂_coeffCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (primrec₂_coeffCode.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hd : Primrec (fun p : ℕ × ℕ => max (degM p.1) (degM p.2)) :=
    Primrec.ite (PrimrecRel.comp Primrec.nat_le (primrec_degM.comp Primrec.fst) (primrec_degM.comp Primrec.snd))
      (primrec_degM.comp Primrec.snd) (primrec_degM.comp Primrec.fst) |>.of_eq (fun ⟨a, b⟩ => by
        dsimp only; split_ifs with h
        · exact (max_eq_right h).symm
        · exact (max_eq_left (le_of_not_ge h)).symm)
  exact Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const 0))
    Primrec.snd
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0))
      Primrec.fst
      (primrec_packPoly hf hd))

private lemma primrec₂_polyMulM : Primrec₂ polyMulM := by
  unfold polyMulM
  have hconv : Primrec₂ (fun (p : ℕ × ℕ) (k : ℕ) => convCoeff p.1 p.2 k) := by
    have hloop : Primrec₂ (fun (q : (ℕ × ℕ) × ℕ) (i : ℕ) => convLoop q.1.1 q.1.2 q.2 i) := by
      have hg : Primrec₂ (fun (q : (ℕ × ℕ) × ℕ) (p : ℕ × ℕ) =>
          zAddN p.2 (zMulN (coeffCode q.1.1 (p.1 + 1)) (coeffCode q.1.2 (q.2 - (p.1 + 1))))) :=
        primrec₂_zAddN.comp (Primrec.snd.comp Primrec.snd)
          (primrec₂_zMulN.comp
            (primrec₂_coeffCode.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
            (primrec₂_coeffCode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
                (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))))
      have h : Primrec₂ (fun (q : (ℕ × ℕ) × ℕ) (i : ℕ) =>
          i.rec (motive := fun _ => ℕ) (zMulN (coeffCode q.1.1 0) (coeffCode q.1.2 q.2))
            fun j acc => zAddN acc (zMulN (coeffCode q.1.1 (j + 1)) (coeffCode q.1.2 (q.2 - (j + 1))))) :=
        Primrec.nat_rec
          (primrec₂_zMulN.comp
            (primrec₂_coeffCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
            (primrec₂_coeffCode.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
          hg
      exact h.of_eq (fun ⟨⟨a, b⟩, k⟩ i => by induction i with | zero => rfl | succ i ih => simp [convLoop, ih])
    exact hloop.comp Primrec.id Primrec.snd
  have hd : Primrec (fun p : ℕ × ℕ => degM p.1 + degM p.2) :=
    Primrec.nat_add.comp (primrec_degM.comp Primrec.fst) (primrec_degM.comp Primrec.snd)
  exact Primrec.ite
    (PrimrecPred.or (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const 0))
      (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0)))
    (Primrec.const 0)
    (primrec_packPoly hconv hd)

-- Bijection `pDec : ℕ ≃ { p : LexPoly ℤ // 0 ≤ p }`
private noncomputable def pDecVal : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 =>
    let p := Nat.unpair n
    if p.2 = 0 then Polynomial.C ((p.1 + 1 : ℕ) : ℤ)
    else Polynomial.C (zDec p.1) + Polynomial.X * pDecVal p.2
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

private lemma pDecVal_zero : pDecVal 0 = 0 := by rw [pDecVal]

private lemma pDecVal_succ (n : ℕ) :
    pDecVal (n + 1) =
      if (Nat.unpair n).2 = 0 then Polynomial.C (((Nat.unpair n).1 + 1 : ℕ) : ℤ)
      else Polynomial.C (zDec (Nat.unpair n).1) + Polynomial.X * pDecVal (Nat.unpair n).2 := by
  rw [pDecVal]

private lemma pDecVal_pos {n : ℕ} (hn : n ≠ 0) : 0 < (pDecVal n).leadingCoeff := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact (hn rfl).elim
    · rw [pDecVal_succ]
      split_ifs with h2
      · rw [Polynomial.leadingCoeff_C]; positivity
      · have hlt : (Nat.unpair n).2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
        have hpos := ih (Nat.unpair n).2 hlt h2
        have hne : pDecVal (Nat.unpair n).2 ≠ 0 := fun h0 => by simp [h0] at hpos
        have hdeg : (Polynomial.C (zDec (Nat.unpair n).1)).degree <
            (Polynomial.X * pDecVal (Nat.unpair n).2).degree := by
          rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hne]
          exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by omega : 0 < 1 + (pDecVal (Nat.unpair n).2).natDegree))
        rw [Polynomial.leadingCoeff_add_of_degree_lt hdeg, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_X, one_mul]
        exact hpos

private lemma tailN_zero (k : ℕ) : tailN 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tailN, tailStep, ih]

private lemma tailN_succ_eq (k m : ℕ) : tailN m (k + 1) = tailN (tailStep m) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tailN, ih]; rfl

private lemma pDecVal_coeff (a i : ℕ) : (pDecVal a).coeff i = zDec (coeffCode a i) := by
  induction i generalizing a with
  | zero =>
    rcases a with _ | n
    · simp [pDecVal_zero, coeffCode, tailN, zDec]
    · rw [pDecVal_succ]; unfold coeffCode tailN
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with h2
      · simp only [Polynomial.coeff_C_zero, zDec, Nat.mul_mod_right, ↓reduceIte,
          Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      · simp [Polynomial.coeff_X_mul_zero]
  | succ i ih =>
    rcases a with _ | n
    · simp [pDecVal_zero, coeffCode, tailN_zero, zDec]
    · have htail : tailN (n + 1) (i + 1) = tailN (Nat.unpair n).2 i := by
        rw [tailN_succ_eq]; simp [tailStep]
      rw [pDecVal_succ]
      split_ifs with h2
      · rw [Polynomial.coeff_C_succ]
        unfold coeffCode; rw [htail, h2, tailN_zero]; simp [zDec]
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul, ih]
        unfold coeffCode; rw [htail]

private lemma pDecVal_natDegree {a : ℕ} (ha : a ≠ 0) : (pDecVal a).natDegree = degM a := by
  have htail_lt : ∀ m, m ≠ 0 → tailStep m < m := by
    rintro (_ | n) hm
    · exact (hm rfl).elim
    · unfold tailStep; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact Nat.lt_succ_of_le (Nat.unpair_right_le n)
  have htail_zero : ∀ i, tailN a i = 0 → ∀ j ≥ i, tailN a j = 0 := by
    intro i hi j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction k with
    | zero => exact hi
    | succ k ihk => simp [tailN, tailStep, ihk (Nat.le_add_right i k)]
  have htail_le : ∀ m i, tailN m i ≤ m - i := by
    intro m i
    induction i generalizing m with
    | zero => simp [tailN]
    | succ i ih =>
      have hstep : ∀ k x, tailN x (k + 1) = tailN (tailStep x) k := by
        intro k; induction k with | zero => intro x; rfl | succ k ihk => intro x; rw [tailN, ihk]; rfl
      rw [hstep]
      by_cases hm : m = 0
      · subst hm; simp only [tailStep, ↓reduceIte]; have := ih 0; omega
      · have hlt := htail_lt m hm
        have h1 := ih (tailStep m)
        omega
  have hdegLoop : ∀ k, (∀ j > k, tailN a j = 0) →
      (∀ i ≤ k, tailN a i ≠ 0 → i ≤ degLoop a k) ∧
      (tailN a (degLoop a k) ≠ 0) ∧
      (∀ j > degLoop a k, tailN a j = 0) := by
    intro k
    induction k with
    | zero =>
      intro hgt
      refine ⟨fun i hi _ => by omega, ?_, hgt⟩
      simpa [degLoop, tailN] using ha
    | succ k ih =>
      intro hgt
      by_cases hk : tailN a (k + 1) = 0
      · have hgt' : ∀ j > k, tailN a j = 0 := fun j hj => by
          by_cases hj1 : j = k + 1
          · rwa [hj1]
          · exact hgt j (by omega)
        rcases ih hgt' with ⟨h1, h2, h3⟩
        refine ⟨fun i hi hni => ?_, ?_, ?_⟩
        · simp only [degLoop, hk, ↓reduceIte]
          by_cases hi1 : i = k + 1
          · exact (hni (hi1 ▸ hk)).elim
          · exact h1 i (by omega) hni
        · simpa [degLoop, hk] using h2
        · simpa [degLoop, hk] using h3
      · refine ⟨fun i hi _ => ?_, ?_, ?_⟩
        · simp only [degLoop, hk, ↓reduceIte]; omega
        · simpa [degLoop, hk] using hk
        · simpa [degLoop, hk] using hgt
  have hgt_a : ∀ j > a, tailN a j = 0 := fun j hj => by
    have := htail_le a j; omega
  rcases hdegLoop a hgt_a with ⟨_, hne, hgt⟩
  have hcoeff_ne : (pDecVal a).coeff (degM a) ≠ 0 := by
    rw [pDecVal_coeff]; unfold coeffCode
    have h1 : tailN a (degM a) ≠ 0 := hne
    rw [if_neg h1]
    have hnext : (Nat.unpair (tailN a (degM a) - 1)).2 = 0 := by
      have h2 := hgt (degM a + 1) (Nat.lt_succ_self _)
      simp only [tailN, tailStep, h1, ↓reduceIte] at h2
      exact h2
    rw [if_pos hnext]; simp [zDec]; omega
  have hcoeff_zero : ∀ j > degM a, (pDecVal a).coeff j = 0 := fun j hj => by
    rw [pDecVal_coeff]; unfold coeffCode
    rw [hgt j hj]; simp [zDec]
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_zero
  · exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne

private lemma pDecVal_packPoly {f : ℕ → ℕ} {d : ℕ}
    (hd : 0 < zDec (f d)) :
    (∀ i ≤ d, (pDecVal (packPoly f d)).coeff i = zDec (f i)) ∧
    (∀ i > d, (pDecVal (packPoly f d)).coeff i = 0) := by
  have hloop : ∀ j (hj : j ≤ d),
      (∀ i ≤ j, (pDecVal (packLoop f d j)).coeff i = zDec (f (d - j + i))) ∧
      (∀ i > j, (pDecVal (packLoop f d j)).coeff i = 0) ∧
      packLoop f d j ≠ 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      have hfd_even : f d % 2 = 0 ∧ 1 ≤ f d / 2 := by
        unfold zDec at hd; split_ifs at hd with h <;> omega
      refine ⟨fun i hi => ?_, fun i hi => ?_, by simp [packLoop]⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        simp only [packLoop, pDecVal_succ, Nat.unpair_pair, ↓reduceIte, Polynomial.coeff_C_zero, Nat.sub_zero, add_zero]
        unfold zDec; rw [if_pos hfd_even.1]; omega
      · simp only [packLoop, pDecVal_succ, Nat.unpair_pair, ↓reduceIte]
        rcases i with _ | i
        · omega
        · exact Polynomial.coeff_C_succ
    | succ j ih =>
      intro hj
      rcases ih (by omega) with ⟨h1, h2, hne⟩
      refine ⟨fun i hi => ?_, fun i hi => ?_, by simp [packLoop]⟩
      · rcases i with _ | i
        · simp only [packLoop, pDecVal_succ, Nat.unpair_pair, hne, ↓reduceIte, Polynomial.coeff_add,
            Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero]
        · simp only [packLoop, pDecVal_succ, Nat.unpair_pair, hne, ↓reduceIte, Polynomial.coeff_add,
            Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
          rw [h1 i (by omega)]
          congr 2; omega
      · rcases i with _ | i
        · omega
        · simp only [packLoop, pDecVal_succ, Nat.unpair_pair, hne, ↓reduceIte, Polynomial.coeff_add,
            Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
          exact h2 i (by omega)
  rcases hloop d le_rfl with ⟨h1, h2, _⟩
  exact ⟨fun i hi => by simpa [packPoly] using h1 i hi, h2⟩

private lemma pDecVal_inj {a b : ℕ} (h : pDecVal a = pDecVal b) : a = b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exfalso; have hpos := pDecVal_pos (Nat.succ_ne_zero b); rw [← h, pDecVal_zero] at hpos; simp at hpos
    · exfalso; have hpos := pDecVal_pos (Nat.succ_ne_zero a); rw [h, pDecVal_zero] at hpos; simp at hpos
    · congr 1
      have h0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
      have hshift : ∀ i, (pDecVal (a + 1)).coeff (i + 1) = (pDecVal (b + 1)).coeff (i + 1) :=
        fun i => congrArg (fun p : Polynomial ℤ => p.coeff (i + 1)) h
      rw [pDecVal_succ, pDecVal_succ] at h h0
      split_ifs at h h0 with ha2 hb2
      · simp only [Polynomial.coeff_C_zero] at h0
        have h1 : (Nat.unpair a).1 = (Nat.unpair b).1 := by omega
        rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, h1, ha2, hb2]
      · exfalso
        have hpos := pDecVal_pos hb2
        have hne : pDecVal (Nat.unpair b).2 ≠ 0 := fun h' => by simp [h'] at hpos
        have hdeg : (Polynomial.C (((Nat.unpair a).1 + 1 : ℕ) : ℤ)).natDegree = 0 := Polynomial.natDegree_C _
        have hdeg2 : 1 ≤ (Polynomial.C (zDec (Nat.unpair b).1) + Polynomial.X * pDecVal (Nat.unpair b).2).natDegree := by
          have hlt : (Polynomial.C (zDec (Nat.unpair b).1)).degree < (Polynomial.X * pDecVal (Nat.unpair b).2).degree := by
            rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hne]
            exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by omega : 0 < 1 + (pDecVal (Nat.unpair b).2).natDegree))
          rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, Polynomial.natDegree_X_mul hne]
          omega
        rw [h] at hdeg; omega
      · exfalso
        have hpos := pDecVal_pos ha2
        have hne : pDecVal (Nat.unpair a).2 ≠ 0 := fun h' => by simp [h'] at hpos
        have hdeg : (Polynomial.C (((Nat.unpair b).1 + 1 : ℕ) : ℤ)).natDegree = 0 := Polynomial.natDegree_C _
        have hdeg2 : 1 ≤ (Polynomial.C (zDec (Nat.unpair a).1) + Polynomial.X * pDecVal (Nat.unpair a).2).natDegree := by
          have hlt : (Polynomial.C (zDec (Nat.unpair a).1)).degree < (Polynomial.X * pDecVal (Nat.unpair a).2).degree := by
            rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hne]
            exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by omega : 0 < 1 + (pDecVal (Nat.unpair a).2).natDegree))
          rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, Polynomial.natDegree_X_mul hne]
          omega
        rw [← h] at hdeg; omega
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero] at h0
        have h1 : (Nat.unpair a).1 = (Nat.unpair b).1 := by
          have := congrArg zEnc h0; rwa [zEnc_zDec, zEnc_zDec] at this
        have hrest : pDecVal (Nat.unpair a).2 = pDecVal (Nat.unpair b).2 := by
          ext i
          have hi := congrArg (fun p : Polynomial ℤ => p.coeff (i + 1)) h
          rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_succ,
              zero_add, zero_add, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul] at hi
          exact hi
        have h2 : (Nat.unpair a).2 = (Nat.unpair b).2 :=
          ih (Nat.unpair a).2 (Nat.lt_succ_of_le (Nat.unpair_right_le a)) hrest
        rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, h1, h2]

private lemma pDecVal_surj (p : Polynomial ℤ) (hp : p = 0 ∨ 0 < p.leadingCoeff) :
    ∃ n : ℕ, pDecVal n = p := by
  rcases hp with rfl | hpos
  · exact ⟨0, pDecVal_zero⟩
  · let f : ℕ → ℕ := fun i => zEnc (p.coeff i)
    have hd : 0 < zDec (f p.natDegree) := by
      simp only [f, zDec_zEnc]; exact hpos
    rcases pDecVal_packPoly hd with ⟨h1, h2⟩
    refine ⟨packPoly f p.natDegree, ?_⟩
    ext i
    by_cases hi : i ≤ p.natDegree
    · rw [h1 i hi]; simp [f, zDec_zEnc]
    · rw [h2 i (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma part3a :
    ∃ (R₁ : Type) (_ : CommRing R₁) (_ : LinearOrder R₁) (_ : IsStrictOrderedRing R₁),
      IsDiscretelyOrderedRing R₁ ∧ IsNonstandardRing R₁ ∧
      (∃ P : ArithPresentation, IsPrimrecPresentation P ∧ IsPresentationOf P R₁) ∧
      ¬ HasEuclideanDivNat R₁ ∧ ¬ SatisfiesIOpen R₁ := by
  have hdisc : IsDiscretelyOrderedRing (LexPoly ℤ) := by
    intro a ha
    have ha' : 0 < a.val.leadingCoeff := (lexPoly_pos_iff a).mp ha
    by_cases hd : a.val.natDegree = 0
    · have ha_eq : a.val = Polynomial.C (R := ℤ) a.val.leadingCoeff := by
        have hlc : a.val.leadingCoeff = a.val.coeff 0 := by
          change a.val.coeff a.val.natDegree = a.val.coeff 0; rw [hd]
        rw [hlc]; exact Polynomial.eq_C_of_natDegree_eq_zero hd
      by_cases h1 : a.val.leadingCoeff = 1
      · left; apply LexPoly.ext; rw [ha_eq, h1]; simp [LexPoly.val_one]
      · right; change 0 < (a.val - (1 : LexPoly ℤ).val).leadingCoeff; simp only [LexPoly.val_one]
        rw [ha_eq, show Polynomial.C a.val.leadingCoeff - (1 : Polynomial ℤ) = Polynomial.C (a.val.leadingCoeff - 1) by simp,
            Polynomial.leadingCoeff_C]
        omega
    · right; change 0 < (a.val - (1 : LexPoly ℤ).val).leadingCoeff; simp only [LexPoly.val_one]
      have hlt : (1 : Polynomial ℤ).degree < a.val.degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree (fun h => by rw [h, Polynomial.leadingCoeff_zero] at ha'; exact lt_irrefl 0 ha')]
        exact_mod_cast Nat.pos_of_ne_zero hd
      rw [sub_eq_add_neg (a := a.val) (b := (1 : Polynomial ℤ)), add_comm, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt)]
      exact ha'
  have hnoeucl : ¬ HasEuclideanDivNat (LexPoly ℤ) := by
    intro heucl
    have hX0 : (0 : LexPoly ℤ) ≤ ⟨(Polynomial.X : Polynomial ℤ)⟩ :=
      Or.inr (by change 0 < ((Polynomial.X : Polynomial ℤ) - (0 : LexPoly ℤ).val).leadingCoeff; simp)
    rcases heucl ⟨(Polynomial.X : Polynomial ℤ)⟩ hX0 2 (by norm_num) with ⟨q, _, r, hr, heq⟩
    have h1 := congrArg (fun p : LexPoly ℤ => p.val.coeff 1) heq
    simp only [LexPoly.val_add, LexPoly.val_mul, LexPoly.val_natCast] at h1
    simp only [Polynomial.coeff_X_one, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_succ, add_zero] at h1
    omega
  refine ⟨LexPoly ℤ, inferInstance, inferInstance, inferInstance, hdisc, ?_, ?_, hnoeucl,
    fun hiopen => hnoeucl (part2 (LexPoly ℤ) hdisc hiopen).1⟩
  · -- IsNonstandardRing (LexPoly ℤ)
    refine ⟨⟨Polynomial.X⟩, fun n => ?_⟩
    change 0 < (Polynomial.X - (n : LexPoly ℤ).val).leadingCoeff
    rw [LexPoly.val_natCast]
    have hlt : (Polynomial.C (n : ℤ)).degree < (Polynomial.X : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt)]
    simp
  · -- Primitive recursive presentation of `LexPoly ℤ`
    let eFun : ℕ → { x : LexPoly ℤ // 0 ≤ x } := fun n =>
      ⟨⟨pDecVal n⟩, (lexPoly_nonneg_iff _).mpr (by
        by_cases hn : n = 0
        · left; subst hn; exact pDecVal_zero
        · right; exact pDecVal_pos hn)⟩
    have hbij : Function.Bijective eFun := by
      constructor
      · intro a b hab
        exact pDecVal_inj (congrArg (fun x : { x : LexPoly ℤ // 0 ≤ x } => x.1.val) hab)
      · rintro ⟨⟨p⟩, hp⟩
        rcases pDecVal_surj p ((lexPoly_nonneg_iff ⟨p⟩).mp hp) with ⟨n, hn⟩
        exact ⟨n, Subtype.ext (LexPoly.ext hn)⟩
    let e : ℕ ≃ { x : LexPoly ℤ // 0 ≤ x } := Equiv.ofBijective eFun hbij
    let P : ArithPresentation :=
      { addM := polyAddM
        mulM := polyMulM
        ltM := fun a b => (e a).1 < (e b).1
        zeroM := 0
        oneM := Nat.pair 0 0 + 1 }
    refine ⟨P, ⟨primrec₂_polyAddM, primrec₂_polyMulM⟩, e, ?_, ?_, ?_, ?_, fun _ _ => Iff.rfl⟩
    · apply LexPoly.ext; rw [LexPoly.val_zero]; exact pDecVal_zero
    · apply LexPoly.ext; rw [LexPoly.val_one]
      change pDecVal (Nat.pair 0 0 + 1) = 1
      rw [pDecVal_succ]; simp
    · intro a b
      apply LexPoly.ext; rw [LexPoly.val_add]
      change pDecVal (polyAddM a b) = pDecVal a + pDecVal b
      unfold polyAddM
      split_ifs with ha hb
      · subst ha; simp [pDecVal]
      · subst hb; simp [pDecVal]
      · have hda := pDecVal_natDegree ha
        have hdb := pDecVal_natDegree hb
        have hpos_a := pDecVal_pos ha
        have hpos_b := pDecVal_pos hb
        have hpos_sum : 0 < (pDecVal a + pDecVal b).leadingCoeff := poly_pos_add hpos_a hpos_b
        have hdeg_sum : (pDecVal a + pDecVal b).natDegree = max (degM a) (degM b) := by
          rw [← hda, ← hdb]
          rcases lt_trichotomy (pDecVal a).natDegree (pDecVal b).natDegree with hlt | heq | hgt
          · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, max_eq_right hlt.le]
          · rw [max_eq_left heq.ge]
            apply le_antisymm
            · exact le_trans (Polynomial.natDegree_add_le _ _) (by rw [heq, max_self])
            · apply Polynomial.le_natDegree_of_ne_zero
              rw [Polynomial.coeff_add, ← Polynomial.leadingCoeff, heq, ← Polynomial.leadingCoeff]
              exact ne_of_gt (add_pos hpos_a hpos_b)
          · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt, max_eq_left hgt.le]
        have hd_pos : 0 < zDec (zAddN (coeffCode a (max (degM a) (degM b))) (coeffCode b (max (degM a) (degM b)))) := by
          rw [zAddN_eq, zDec_zEnc, ← pDecVal_coeff, ← pDecVal_coeff, ← Polynomial.coeff_add, ← hdeg_sum]
          exact hpos_sum
        rcases pDecVal_packPoly (f := fun i => zAddN (coeffCode a i) (coeffCode b i)) (d := max (degM a) (degM b)) hd_pos with ⟨h1, h2⟩
        ext i
        by_cases hi : i ≤ max (degM a) (degM b)
        · rw [h1 i hi, zAddN_eq, zDec_zEnc, ← pDecVal_coeff, ← pDecVal_coeff, Polynomial.coeff_add]
        · rw [h2 i (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    · intro a b
      apply LexPoly.ext; rw [LexPoly.val_mul]
      change pDecVal (polyMulM a b) = pDecVal a * pDecVal b
      unfold polyMulM
      split_ifs with hab
      · rcases hab with rfl | rfl <;> simp [pDecVal]
      · push Not at hab
        rcases hab with ⟨ha, hb⟩
        have hda := pDecVal_natDegree ha
        have hdb := pDecVal_natDegree hb
        have hpos_a := pDecVal_pos ha
        have hpos_b := pDecVal_pos hb
        have hne_a : pDecVal a ≠ 0 := fun h => by simp [h] at hpos_a
        have hne_b : pDecVal b ≠ 0 := fun h => by simp [h] at hpos_b
        have hconv_eq : ∀ k, zDec (convCoeff a b k) = (pDecVal a * pDecVal b).coeff k := by
          intro k
          have hloop : ∀ i ≤ k, zDec (convLoop a b k i) =
              ∑ j ∈ Finset.range (i + 1), (pDecVal a).coeff j * (pDecVal b).coeff (k - j) := by
            intro i
            induction i with
            | zero =>
              intro _
              simp [convLoop, zMulN_eq, zDec_zEnc, pDecVal_coeff]
            | succ i ih =>
              intro hi
              rw [convLoop, zAddN_eq, zDec_zEnc, ih (by omega), zMulN_eq, zDec_zEnc,
                  ← pDecVal_coeff, ← pDecVal_coeff, ← Finset.sum_range_succ]
          rw [convCoeff, hloop k le_rfl, Polynomial.coeff_mul]
          exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (pDecVal a).coeff i * (pDecVal b).coeff j) k).symm
        have hdeg_mul : (pDecVal a * pDecVal b).natDegree = degM a + degM b := by
          rw [Polynomial.natDegree_mul hne_a hne_b, hda, hdb]
        have hd_pos : 0 < zDec (convCoeff a b (degM a + degM b)) := by
          rw [hconv_eq, ← hdeg_mul]
          exact poly_pos_mul hpos_a hpos_b
        rcases pDecVal_packPoly (f := fun k => convCoeff a b k) (d := degM a + degM b) hd_pos with ⟨h1, h2⟩
        ext i
        by_cases hi : i ≤ degM a + degM b
        · rw [h1 i hi, hconv_eq]
        · rw [h2 i (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

end OMA_mo_315615

theorem OMA.solution : type_of% @OMA.S_mo_315615.main :=
  ⟨OMA_mo_315615.part1, OMA_mo_315615.part2,
   ⟨OMA_mo_315615.part3a, OMA_mo_315615.part3b⟩,
   ⟨OMA_mo_315615.part4a, OMA_mo_315615.part4b⟩⟩
