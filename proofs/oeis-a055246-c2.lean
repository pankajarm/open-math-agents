import OMAStatements.S_oeis_a055246_c2
import Mathlib

/-!
Proof of OMA.S_oeis_a055246_c2.main.
Credit: @pankajarm (corrected edition oeis-a055246-c2).
The generative-set proof for `Gen` adapts the proof of `oeis-a055246` on upstream main by
@Genbox (PR 33104), @MLGSW4G (PR 165426), and @dreadloop (PR 288729) (parent statement
PR 21920 by @esracummings31-blip).
-/

namespace OMA.P_oeis_a055246_c2

open OMA.S_oeis_a055246_c2

private def f (t : ℕ) : ℕ :=
  Nat.ofDigits 3 (Nat.digits 2 t)

private lemma f_zero : f 0 = 0 := rfl

private lemma f_double (t : ℕ) : f (2 * t) = 3 * f t := by
  rcases t with _ | t
  · rfl
  · rw [f, Nat.digits_base_mul (by simp) (by simp), Nat.ofDigits_cons, ← f]
    omega

private lemma f_odd (t : ℕ) : f (2 * t + 1) = 3 * f t + 1 := by
  rw [f, Nat.digits_eq_cons_digits_div (by simp) (by omega), Nat.ofDigits_cons, ← f,
    show (2 * t + 1) / 2 = t by omega]
  omega

private lemma f_strictMono : StrictMono f := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    have ha : a = 2 * (a / 2) + a % 2 := by omega
    have hb : b = 2 * (b / 2) + b % 2 := by omega
    have hfa : f a = 3 * f (a / 2) + a % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · have : a = 2 * (a / 2) := by omega
        conv_lhs => rw [this]
        rw [f_double, h]
        omega
      · have : a = 2 * (a / 2) + 1 := by omega
        conv_lhs => rw [this]
        rw [f_odd, h]
    have hfb : f b = 3 * f (b / 2) + b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one b with h | h
      · have : b = 2 * (b / 2) := by omega
        conv_lhs => rw [this]
        rw [f_double, h]
        omega
      · have : b = 2 * (b / 2) + 1 := by omega
        conv_lhs => rw [this]
        rw [f_odd, h]
    rw [hfa, hfb]
    by_cases hq : a / 2 < b / 2
    · have hlt := ih (b / 2) (by omega) hq
      omega
    · have heq : a / 2 = b / 2 := by omega
      rw [heq]
      omega

private lemma cantorSurviving_eq (k : ℕ) :
    cantorSurviving k =
      (List.range (2 ^ k)).map fun m =>
        ((2 * f m : ℚ) / 3 ^ k, ((2 * f m + 1 : ℕ) : ℚ) / 3 ^ k) := by
  induction k with
  | zero =>
    simp [cantorSurviving, f_zero]
  | succ k ih =>
    rw [cantorSurviving, ih, List.flatMap_map]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2]
    apply List.ext_getElem
    · simp [List.length_flatMap]
      ring
    · intro i hi1 hi2
      have hi : i < 2 * 2 ^ k := by simpa using hi2
      have hflat :
          ∀ (L : List ℕ) (g : ℕ → (ℚ × ℚ) × (ℚ × ℚ)) (j : ℕ) (hj : j < 2 * L.length),
            (L.flatMap fun x => [(g x).1, (g x).2])[j]'(by
              simp [List.length_flatMap]; omega) =
              if j % 2 = 0 then (g (L[j / 2]'(by omega))).1
              else (g (L[j / 2]'(by omega))).2 := by
        intro L g
        induction L with
        | nil => intro j hj; simp at hj
        | cons x xs ihL =>
          intro j hj
          rcases j with _ | _ | j
          · simp
          · simp
          · have hj' : j < 2 * xs.length := by simp at hj; omega
            have hstep := ihL j hj'
            have hmod : (j + 2) % 2 = j % 2 := by omega
            have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              List.getElem_cons_succ, hmod, hdiv]
            exact hstep
      let g : ℕ → (ℚ × ℚ) × (ℚ × ℚ) := fun m =>
        ((((2 * f m : ℚ) / 3 ^ k),
          ((2 * f m : ℚ) / 3 ^ k) +
            ((((2 * f m + 1 : ℕ) : ℚ) / 3 ^ k) - ((2 * f m : ℚ) / 3 ^ k)) / 3),
         (((2 * f m : ℚ) / 3 ^ k) +
            2 * ((((2 * f m + 1 : ℕ) : ℚ) / 3 ^ k) - ((2 * f m : ℚ) / 3 ^ k)) / 3,
          (((2 * f m + 1 : ℕ) : ℚ) / 3 ^ k)))
      have hget := hflat (List.range (2 ^ k)) g i (by simpa using hi)
      change (List.flatMap (fun x => [(g x).1, (g x).2]) (List.range (2 ^ k)))[i]'hi1 = _
      rw [hget]
      simp only [List.getElem_map, List.getElem_range]
      rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
      · have hi_eq : i = 2 * (i / 2) := by omega
        simp only [hmod, ↓reduceIte, g]
        conv_rhs => rw [hi_eq, f_double]
        push_cast
        ext <;> ring
      · have hi_eq : i = 2 * (i / 2) + 1 := by omega
        simp only [hmod, one_ne_zero, ↓reduceIte, g]
        conv_rhs => rw [hi_eq, f_odd]
        push_cast
        ext <;> ring

private lemma cantorErased_eq (k : ℕ) (hk : 1 ≤ k) :
    cantorErased k =
      (List.range (2 ^ (k - 1))).map fun m =>
        (((6 * f m + 1 : ℕ) : ℚ) / 3 ^ k, ((6 * f m + 2 : ℕ) : ℚ) / 3 ^ k) := by
  rw [cantorErased, cantorSurviving_eq, List.map_map]
  apply List.map_congr_left
  intro m _
  have hk' : k = (k - 1) + 1 := by omega
  simp only [Function.comp_apply]
  conv_rhs => rw [hk']
  push_cast
  ext <;> ring

private lemma le_two_pow_pred (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  rcases n with _ | n
  · omega
  · simp only [Nat.add_sub_cancel]
    induction n with
    | zero => norm_num
    | succ n ih =>
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]
      omega

private lemma a_eq_closed (n : ℕ) (hn : 1 ≤ n) : a n = 6 * f (n - 1) + 1 := by
  rw [a, cantorErased_eq n hn]
  have hlt : n - 1 < 2 ^ (n - 1) := by
    have := le_two_pow_pred n hn
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some]
  have hne : (3 : ℚ) ^ n ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hne, Rat.num_natCast, Int.toNat_natCast]

private lemma cantor_intervals (k : ℕ) (hk : 1 ≤ k) :
    (cantorErased k).length = 2 ^ (k - 1) ∧
    ∀ n, 1 ≤ n → n ≤ 2 ^ (k - 1) →
      (cantorErased k)[n - 1]? =
        some ((a n : ℚ) / 3 ^ k, ((1 + a n : ℕ) : ℚ) / 3 ^ k) := by
  rw [cantorErased_eq k hk]
  refine ⟨by simp, ?_⟩
  intro n hn hle
  have hlt : n - 1 < 2 ^ (k - 1) := by omega
  rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, a_eq_closed n hn]
  congr 1
  ext
  · rfl
  · push_cast
    ring

private lemma gen_f (t : ℕ) : Gen (6 * f t + 1) :=
  t.evenOddRec Gen.one
    (fun n ih => by rw [f_double]; convert ih.f using 1; omega)
    (fun n ih => by rw [f_odd]; convert ih.g using 1; omega)

private lemma range_a_eq_gen : {x : ℕ | ∃ n, 1 ≤ n ∧ a n = x} = {x : ℕ | Gen x} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [a_eq_closed n hn]
    exact gen_f _
  · intro h
    have : ∃ t, x = 6 * f t + 1 := h.rec ⟨0, by simp [f_zero]⟩
      (fun y _ ih => by obtain ⟨t, rfl⟩ := ih; exact ⟨2 * t, by rw [f_double]; omega⟩)
      (fun y _ ih => by obtain ⟨t, rfl⟩ := ih; exact ⟨2 * t + 1, by rw [f_odd]; omega⟩)
    obtain ⟨t, rfl⟩ := this
    exact ⟨t + 1, by omega, by rw [a_eq_closed (t + 1) (by omega)]; simp⟩

private lemma gen191107_f (t : ℕ) : Gen191107 (3 * f t + 1) :=
  t.evenOddRec Gen191107.one
    (fun n ih => by rw [f_double]; convert ih.f using 1; omega)
    (fun n ih => by rw [f_odd]; exact ih.g)

private lemma gen191107_iff (x : ℕ) : Gen191107 x ↔ ∃ t, x = 3 * f t + 1 := by
  constructor
  · intro h
    exact h.rec ⟨0, by simp [f_zero]⟩
      (fun y _ ih => by obtain ⟨t, rfl⟩ := ih; exact ⟨2 * t, by rw [f_double]; omega⟩)
      (fun y _ ih => by obtain ⟨t, rfl⟩ := ih; exact ⟨2 * t + 1, by rw [f_odd]⟩)
  · rintro ⟨t, rfl⟩
    exact gen191107_f t

private lemma strictMono_eq_of_range_eq {u v : ℕ → ℕ} (hu : StrictMono u) (hv : StrictMono v)
    (hr : Set.range u = Set.range v) (n : ℕ) : u n = v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hmem_u : ∃ j, v j = u n := by
      have : u n ∈ Set.range v := hr ▸ ⟨n, rfl⟩
      exact this
    have hmem_v : ∃ i, u i = v n := by
      have : v n ∈ Set.range u := hr.symm ▸ ⟨n, rfl⟩
      exact this
    obtain ⟨j, hj⟩ := hmem_u
    obtain ⟨i, hi⟩ := hmem_v
    have hj_ge : n ≤ j := by
      by_contra hlt
      have hlt' : j < n := by omega
      have h1 : u j = v j := ih j hlt'
      have h2 : u j < u n := hu hlt'
      omega
    have hi_ge : n ≤ i := by
      by_contra hlt
      have hlt' : i < n := by omega
      have h1 : u i = v i := ih i hlt'
      have h2 : v i < v n := hv hlt'
      omega
    have hle1 : v n ≤ u n := hj ▸ hv.monotone hj_ge
    have hle2 : u n ≤ v n := hi ▸ hu.monotone hi_ge
    omega

private lemma nth_gen191107 (t : ℕ) : Nat.nth Gen191107 t = 3 * f t + 1 := by
  let g : ℕ → ℕ := fun m => 3 * f m + 1
  have hg : StrictMono g := fun a b hab => by
    have := f_strictMono hab
    dsimp [g]
    omega
  have hrange : Set.range g = {x | Gen191107 x} := by
    ext x
    simp [g, gen191107_iff, eq_comm]
  have hinf : Set.Infinite {x | Gen191107 x} := by
    rw [← hrange]
    exact Set.infinite_range_of_injective hg.injective
  have hnth_mono : StrictMono (Nat.nth Gen191107) := Nat.nth_strictMono hinf
  have hnth_range : Set.range (Nat.nth Gen191107) = {x | Gen191107 x} :=
    Nat.range_nth_of_infinite hinf
  exact strictMono_eq_of_range_eq hnth_mono hg (hnth_range.trans hrange.symm) t

private lemma a_eq_A191107 (n : ℕ) (hn : 1 ≤ n) : a n = 2 * A191107 n - 1 := by
  rw [a_eq_closed n hn, A191107, nth_gen191107]
  omega

private lemma f_mod3_ne_two (t : ℕ) : f t % 3 ≠ 2 := by
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · rw [f_double]; omega
  · rw [f_odd]; omega

private lemma f_div3_mem (t : ℕ) : ∃ s, f s = f t / 3 := by
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · exact ⟨s, by rw [f_double]; omega⟩
  · exact ⟨s, by rw [f_odd]; omega⟩

private lemma f_no_3ap (x y z : ℕ) (hx : ∃ t, f t = x) (hy : ∃ t, f t = y) (hz : ∃ t, f t = z)
    (hap : x + z = 2 * y) : x = y ∧ y = z := by
  induction y using Nat.strong_induction_on generalizing x z with
  | h y ih =>
    obtain ⟨tx, rfl⟩ := hx
    obtain ⟨ty, rfl⟩ := hy
    obtain ⟨tz, rfl⟩ := hz
    have hmx : f tx % 3 = 0 ∨ f tx % 3 = 1 := by have := f_mod3_ne_two tx; omega
    have hmy : f ty % 3 = 0 ∨ f ty % 3 = 1 := by have := f_mod3_ne_two ty; omega
    have hmz : f tz % 3 = 0 ∨ f tz % 3 = 1 := by have := f_mod3_ne_two tz; omega
    have hmod : f tx % 3 = f ty % 3 ∧ f ty % 3 = f tz % 3 := by
      rcases hmx with h | h <;> rcases hmy with h' | h' <;> rcases hmz with h'' | h'' <;> omega
    by_cases hy0 : f ty = 0
    · omega
    · have hdiv_eq : f tx / 3 + f tz / 3 = 2 * (f ty / 3) := by omega
      have hsub := ih (f ty / 3) (by omega) (f tx / 3) (f tz / 3)
        (f_div3_mem tx) (f_div3_mem ty) (f_div3_mem tz) hdiv_eq
      omega

private def gx : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if (k + 1) % 3 = 1 then 3 * gx ((k + 1) / 3) + 1
    else 3 * gx ((k + 1) / 3)
termination_by k => k

private def gy : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if (k + 1) % 3 = 0 then 3 * gy ((k + 1) / 3)
    else 3 * gy ((k + 1) / 3) + 1
termination_by k => k

private lemma gx_gy_props (k : ℕ) :
    gx k + k = 2 * gy k ∧ gx k ≤ gy k ∧ gy k ≤ k ∧
    (∃ t, f t = gx k) ∧ (∃ t, f t = gy k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · refine ⟨by simp [gx, gy], by simp [gx, gy], by simp [gy],
        ⟨0, by simp [f_zero, gx]⟩, ⟨0, by simp [f_zero, gy]⟩⟩
    · have hlt : (k + 1) / 3 < k + 1 := by omega
      obtain ⟨hap, hle1, hle2, ⟨tx, htx⟩, ⟨ty, hty⟩⟩ := ih ((k + 1) / 3) hlt
      rw [gx, gy]
      have hmod : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · simp only [h0, zero_ne_one, ↓reduceIte]
        refine ⟨by omega, by omega, by omega,
          ⟨2 * tx, by rw [f_double, htx]⟩, ⟨2 * ty, by rw [f_double, hty]⟩⟩
      · simp only [h1, one_ne_zero, ↓reduceIte]
        refine ⟨by omega, by omega, by omega,
          ⟨2 * tx + 1, by rw [f_odd, htx]⟩, ⟨2 * ty + 1, by rw [f_odd, hty]⟩⟩
      · simp only [h2, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, ↓reduceIte]
        refine ⟨by omega, by omega, by omega,
          ⟨2 * tx, by rw [f_double, htx]⟩, ⟨2 * ty + 1, by rw [f_odd, hty]⟩⟩

private lemma A003278_eq (n : ℕ) (hn : 1 ≤ n) : A003278 n = f (n - 1) + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hprev : ∀ i, i < n → 1 ≤ i → A003278 i = f (i - 1) + 1 := fun i hi hi1 => ih i hi hi1
    have hunfold :
        A003278 n =
          letI := Classical.decPred (SzekeresValid n fun i _ => A003278 i)
          Nat.find (show ∃ k, SzekeresValid n (fun i _ => A003278 i) k from by
            let M := (Finset.range n).attach.sup fun x => A003278 x.1
            refine ⟨2 * M + 1, by omega, ?_, ?_⟩
            · intro i hi _
              dsimp only
              have hle : A003278 i ≤ M :=
                Finset.le_sup (f := fun x : {x // x ∈ Finset.range n} => A003278 x.1)
                  (Finset.mem_attach _ ⟨i, Finset.mem_range.mpr hi⟩)
              omega
            · intro i j hi hj _ _ _
              dsimp only
              have hli : A003278 i ≤ M :=
                Finset.le_sup (f := fun x : {x // x ∈ Finset.range n} => A003278 x.1)
                  (Finset.mem_attach _ ⟨i, Finset.mem_range.mpr hi⟩)
              have hlj : A003278 j ≤ M :=
                Finset.le_sup (f := fun x : {x // x ∈ Finset.range n} => A003278 x.1)
                  (Finset.mem_attach _ ⟨j, Finset.mem_range.mpr hj⟩)
              omega) := by
      conv_lhs => rw [A003278, Nat.strongRecOn]
      rw [WellFounded.fix_eq]
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      rfl
    rw [hunfold]
    let := Classical.decPred (SzekeresValid n fun i _ => A003278 i)
    refine (Nat.find_eq_iff _).mpr ⟨?_, ?_⟩
    · refine ⟨by omega, ?_, ?_⟩
      · intro i hi hi1
        dsimp only
        rw [hprev i hi hi1]
        have hlt : f (i - 1) < f (n - 1) := f_strictMono (by omega)
        omega
      · intro i j hi hj hi1 hj1 hij
        dsimp only
        rw [hprev i hi hi1, hprev j hj hj1]
        constructor
        · intro heq
          have hap : f (i - 1) + f (n - 1) = 2 * f (j - 1) := by omega
          have ⟨h1, _⟩ := f_no_3ap _ _ _ ⟨i - 1, rfl⟩ ⟨j - 1, rfl⟩ ⟨n - 1, rfl⟩ hap
          have := f_strictMono.injective h1
          omega
        · intro heq
          have hap : f (i - 1) + f (j - 1) = 2 * f (n - 1) := by omega
          have ⟨h1, _⟩ := f_no_3ap _ _ _ ⟨i - 1, rfl⟩ ⟨n - 1, rfl⟩ ⟨j - 1, rfl⟩ hap
          have := f_strictMono.injective h1
          omega
    · intro k hk hval
      rcases hval with ⟨hk1, hne, hnoap⟩
      by_cases hmem : ∃ t, f t = k - 1
      · obtain ⟨t, ht⟩ := hmem
        have htlt : t < n - 1 := by
          by_contra hge
          have hle : f (n - 1) ≤ f t := f_strictMono.monotone (by omega)
          omega
        have hcontra := hne (t + 1) (by omega) (by omega)
        dsimp only at hcontra
        rw [hprev (t + 1) (by omega) (by omega)] at hcontra
        simp only [Nat.add_sub_cancel] at hcontra
        omega
      · obtain ⟨hap, hle1, hle2, ⟨tx, htx⟩, ⟨ty, hty⟩⟩ := gx_gy_props (k - 1)
        have hlt_y : gy (k - 1) < k - 1 := by
          by_contra hge
          have heq : gy (k - 1) = k - 1 := by omega
          exact hmem ⟨ty, by rw [hty, heq]⟩
        have hlt_x : gx (k - 1) < gy (k - 1) := by omega
        have htx_lt : tx < n - 1 := by
          by_contra hge
          have hle : f (n - 1) ≤ f tx := f_strictMono.monotone (by omega)
          omega
        have hty_lt : ty < n - 1 := by
          by_contra hge
          have hle : f (n - 1) ≤ f ty := f_strictMono.monotone (by omega)
          omega
        have htx_ne_ty : tx ≠ ty := by
          intro heq
          rw [heq] at htx
          omega
        have hcontra := (hnoap (tx + 1) (ty + 1) (by omega) (by omega) (by omega) (by omega)
          (by omega)).1
        dsimp only at hcontra
        rw [hprev (tx + 1) (by omega) (by omega), hprev (ty + 1) (by omega) (by omega)] at hcontra
        simp only [Nat.add_sub_cancel] at hcontra
        omega

private lemma a_eq_A003278 (n : ℕ) (hn : 1 ≤ n) : a n = 6 * A003278 n - 5 := by
  rw [a_eq_closed n hn, A003278_eq n hn]
  omega

private lemma a_shift_mul (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    3 ^ k * a n = a ((2 * n - 1) * 2 ^ (k - 1)) + 2 := by
  rcases k with _ | k
  · omega
  · simp only [Nat.add_sub_cancel]
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      have h1 : 1 ≤ 2 * n - 1 := by omega
      rw [a_eq_closed n hn, a_eq_closed (2 * n - 1) h1]
      have hsub : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
      rw [hsub, f_double]
      omega
    | succ k ih =>
      set M := (2 * n - 1) * 2 ^ k with hM
      have hM1 : 1 ≤ M := by
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hodd : 1 ≤ 2 * n - 1 := by omega
        exact Nat.mul_pos hodd hpow
      have hnext : (2 * n - 1) * 2 ^ (k + 1) = 2 * M := by
        rw [hM, pow_succ]
        ring
      have h2M1 : 1 ≤ 2 * M := by omega
      rw [hnext, a_eq_closed (2 * M) h2M1]
      have hsub : 2 * M - 1 = 2 * (M - 1) + 1 := by omega
      rw [hsub, f_odd]
      have hAM := a_eq_closed M hM1
      rw [pow_succ', mul_assoc, ih (by omega)]
      omega

private lemma a_shift_div (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    a n = (a ((2 * n - 1) * 2 ^ (k - 1)) + 2) / 3 ^ k := by
  rw [← a_shift_mul n hn k hk]
  exact (Nat.mul_div_right (a n) (by positivity)).symm

private lemma main_proof : type_of% @OMA.S_oeis_a055246_c2.main := by
  refine ⟨cantor_intervals, a_eq_closed, ?_, range_a_eq_gen, a_eq_A191107, a_eq_A003278, ?_⟩
  · intro m n hm hmn
    rw [a_eq_closed m hm, a_eq_closed n (by omega)]
    have hlt := f_strictMono (show m - 1 < n - 1 by omega)
    omega
  · intro n hn k hk
    exact ⟨a_shift_mul n hn k hk, a_shift_div n hn k hk⟩

end OMA.P_oeis_a055246_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a055246_c2.main :=
  OMA.P_oeis_a055246_c2.main_proof
