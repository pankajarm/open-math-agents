import OMAStatements.S_mo_354074
import Mathlib

open OMA.S_mo_354074

lemma W15h_inv_le {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : 1 / (y : ℚ) ≤ 1 / x := by
  apply one_div_le_one_div_of_le
  · exact_mod_cast hx
  · exact_mod_cast h

lemma W15h_key3 (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : 1 / (a : ℚ) + 1 / b + 1 / c < 1) : 1 / (a : ℚ) + 1 / b + 1 / c ≤ 41 / 42 := by
  rcases lt_or_ge a 4 with h4 | h4
  · interval_cases a
    · rcases lt_or_ge b 6 with hb6 | hb6
      · interval_cases b
        · have := W15h_inv_le (by omega) hbc
          norm_num at h this ⊢
          have : (0:ℚ) < 1 / c := by positivity
          linarith
        · rcases lt_or_ge c 7 with hc | hc
          · interval_cases c <;> norm_num at h
          · have := W15h_inv_le (by omega) hc
            norm_num at this ⊢; linarith
        · rcases lt_or_ge c 5 with hc | hc
          · interval_cases c; norm_num at h
          · have := W15h_inv_le (by omega) hc
            norm_num at this ⊢; linarith
        · have := W15h_inv_le (by omega) hbc
          norm_num at this ⊢; linarith
      · have h1 := W15h_inv_le (by omega) hb6
        have h2 := W15h_inv_le (by omega) (hb6.trans hbc)
        norm_num at h1 h2 ⊢; linarith
    · rcases lt_or_ge b 4 with hb | hb
      · interval_cases b
        rcases lt_or_ge c 4 with hc | hc
        · interval_cases c; norm_num at h
        · have := W15h_inv_le (by omega) hc
          norm_num at this ⊢; linarith
      · have h1 := W15h_inv_le (by omega) hb
        have h2 := W15h_inv_le (by omega) (hb.trans hbc)
        norm_num at h1 h2 ⊢; linarith
  · have h0 := W15h_inv_le (by omega) h4
    have h1 := W15h_inv_le (by omega) (h4.trans hab)
    have h2 := W15h_inv_le (by omega) (h4.trans (hab.trans hbc))
    norm_num at h0 h1 h2 ⊢; linarith

lemma W15h_key3' (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : 1 / (a : ℚ) + 1 / b + 1 / c < 1) : 1 / (a : ℚ) + 1 / b + 1 / c ≤ 41 / 42 := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  all_goals first
    | (have := W15h_key3 a b c ha h1 h2 (by linarith); linarith)
    | (have := W15h_key3 a c b ha h3 h2 (by linarith); linarith)
    | (have := W15h_key3 b a c hb h1 h3 (by linarith); linarith)
    | (have := W15h_key3 b c a hb h2 h3 (by linarith); linarith)
    | (have := W15h_key3 c a b hc h3 h1 (by linarith); linarith)
    | (have := W15h_key3 c b a hc h2 h1 (by linarith); linarith)

lemma W15h_half (x : ℕ) (hx : 2 ≤ x) : (x : ℚ)⁻¹ ≤ 1 / 2 := by
  have := W15h_inv_le (by norm_num) hx
  simpa [one_div] using this

lemma W15h_third (x : ℕ) (hx : 3 ≤ x) : (x : ℚ)⁻¹ ≤ 1 / 3 := by
  have := W15h_inv_le (by norm_num) hx
  simpa [one_div] using this

lemma W15h_pos (x : ℕ) (hx : 2 ≤ x) : (0 : ℚ) < (x : ℚ)⁻¹ := by
  have : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  positivity

lemma W15h_two (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : 0 < 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹) :
    1 / 6 ≤ 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ := by
  rcases eq_or_lt_of_le ha with ha' | ha' <;> rcases eq_or_lt_of_le hb with hb' | hb'
  · subst ha' hb'; norm_num at h
  · subst ha'
    have := W15h_third b (by omega)
    norm_num at this ⊢; linarith
  · subst hb'
    have := W15h_third a (by omega)
    norm_num at this ⊢; linarith
  · have := W15h_third a (by omega)
    have := W15h_third b (by omega)
    linarith

lemma W15h_four (a b c d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (h : 0 < 2 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ - (d : ℚ)⁻¹) :
    1 / 6 ≤ 2 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ - (d : ℚ)⁻¹ := by
  have h1 := W15h_half a ha
  have h2 := W15h_half b hb
  have h3 := W15h_half c hc
  have h4 := W15h_half d hd
  rcases eq_or_lt_of_le ha with ha' | ha'
  · rcases eq_or_lt_of_le hb with hb' | hb'
    · rcases eq_or_lt_of_le hc with hc' | hc'
      · rcases eq_or_lt_of_le hd with hd' | hd'
        · subst ha' hb' hc' hd'; norm_num at h
        · have := W15h_third d (by omega); linarith
      · have := W15h_third c (by omega); linarith
    · have := W15h_third b (by omega); linarith
  · have := W15h_third a (by omega); linarith

lemma W15h_lower (L : List ℕ) (hL : ∀ n ∈ L, 2 ≤ n) :
    (L.length : ℚ) / 2 ≤ coneContrib L := by
  unfold coneContrib
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h2 := W15h_half a (hL a (by simp))
    have ih' := ih (fun n hn => hL n (by simp [hn]))
    push_cast
    linarith

lemma W15h_bound (g' n' : ℕ) (ms : List ℕ) (hm : ∀ x ∈ ms, 2 ≤ x)
    (he : 0 < negOrbEuler g' n' ms) :
    1 / 42 ≤ negOrbEuler g' n' ms ∧ (1 ≤ n' → 1 / 6 ≤ negOrbEuler g' n' ms) := by
  have hS := W15h_lower ms hm
  have hlen : (0 : ℚ) ≤ ms.length := by positivity
  unfold negOrbEuler at he ⊢
  rcases le_or_gt 3 (2 * g' + n') with hbig | hsmall
  · have : (3 : ℚ) ≤ 2 * g' + n' := by exact_mod_cast hbig
    constructor
    · linarith
    · intro _; linarith
  · rcases ms with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
    · simp only [coneContrib, List.map_nil, List.sum_nil, add_zero] at he
      have : (2 * g' + n' : ℚ) ≤ 2 := by exact_mod_cast (show 2 * g' + n' ≤ 2 by omega)
      linarith
    · have ha := hm a (by simp)
      simp only [coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at he ⊢
      have h1 := W15h_half a ha
      have h0 := W15h_pos a ha
      rcases (show 2 * g' + n' = 2 ∨ 2 * g' + n' ≤ 1 by omega) with h2 | h2
      · have : (2 * g' + n' : ℚ) = 2 := by exact_mod_cast h2
        constructor
        · linarith
        · intro _; linarith
      · have : (2 * g' + n' : ℚ) ≤ 1 := by exact_mod_cast h2
        linarith
    · have ha := hm a (by simp)
      have hb := hm b (by simp)
      simp only [coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at he ⊢
      have h1 := W15h_half a ha
      have h1' := W15h_half b hb
      have h0 := W15h_pos a ha
      have h0' := W15h_pos b hb
      rcases (show 2 * g' + n' = 2 ∨ 2 * g' + n' = 1 ∨ 2 * g' + n' = 0 by omega) with
        h2 | h2 | h2
      · have : (2 * g' + n' : ℚ) = 2 := by exact_mod_cast h2
        constructor
        · linarith
        · intro _; linarith
      · have : (2 * g' + n' : ℚ) = 1 := by exact_mod_cast h2
        have key := W15h_two a b ha hb (by linarith)
        constructor
        · linarith
        · intro _; linarith
      · have : (2 * g' + n' : ℚ) = 0 := by exact_mod_cast h2
        linarith
    · have ha := hm a (by simp)
      have hb := hm b (by simp)
      have hc := hm c (by simp)
      simp only [coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at he ⊢
      have h1 := W15h_half a ha
      have h1' := W15h_half b hb
      have h1'' := W15h_half c hc
      rcases (show 1 ≤ 2 * g' + n' ∨ 2 * g' + n' = 0 by omega) with h2 | h2
      · have : (1 : ℚ) ≤ 2 * g' + n' := by exact_mod_cast h2
        constructor
        · linarith
        · intro _; linarith
      · have : (2 * g' + n' : ℚ) = 0 := by exact_mod_cast h2
        have key := W15h_key3' a b c ha hb hc (by simp only [one_div]; linarith)
        simp only [one_div] at key
        constructor
        · linarith
        · intro h; omega
    · have ha := hm a (by simp)
      have hb := hm b (by simp)
      have hc := hm c (by simp)
      have hd := hm d (by simp)
      simp only [coneContrib, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at he ⊢
      have h1 := W15h_half a ha
      have h1' := W15h_half b hb
      have h1'' := W15h_half c hc
      have h1''' := W15h_half d hd
      rcases (show 1 ≤ 2 * g' + n' ∨ 2 * g' + n' = 0 by omega) with h2 | h2
      · have : (1 : ℚ) ≤ 2 * g' + n' := by exact_mod_cast h2
        constructor
        · linarith
        · intro _; linarith
      · have : (2 * g' + n' : ℚ) = 0 := by exact_mod_cast h2
        have key := W15h_four a b c d ha hb hc hd (by linarith)
        constructor
        · linarith
        · intro h; omega
    · simp only [List.length_cons] at hS
      push_cast at hS
      have : (0 : ℚ) ≤ 2 * g' + n' := by positivity
      have : (0 : ℚ) ≤ t.length := by positivity
      constructor
      · linarith
      · intro _; linarith

lemma W15h_part1 (g n N g' n' : ℕ) (ms : List ℕ) (hgn : 2 < 2 * g + n)
    (hm : ∀ m ∈ ms, 2 ≤ m) (hRH : SatisfiesRH g n N g' n' ms) :
    0 < negOrbEuler g' n' ms ∧ (N : ℚ) * negOrbEuler g' n' ms = negEuler g n := by
  unfold SatisfiesRH at hRH
  have h3 : (3 : ℚ) ≤ 2 * g + n := by exact_mod_cast hgn
  have hN : (0 : ℚ) ≤ N := by positivity
  have hneg : (negEuler g n : ℚ) = 2 * g + n - 2 := by
    unfold negEuler
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  constructor
  · by_contra hv
    push Not at hv
    have := mul_nonpos_of_nonneg_of_nonpos hN hv
    linarith
  · rw [hneg, hRH]

lemma W15h_sum (N : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, 1 ≤ d ∧ d ∣ N) :
    (((ds.map (fun d => N / d)).sum : ℕ) : ℚ) = N * ((ds.length : ℚ) - coneContrib ds) := by
  induction ds with
  | nil => simp [coneContrib]
  | cons d t ih =>
    have hd := h d (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have hd0 : (d : ℚ) ≠ 0 := by
      have : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
      exact this.ne'
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons]
    rw [Nat.cast_div hd.2 hd0, ih']
    simp only [coneContrib, List.map_cons, List.sum_cons]
    field_simp
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_354074.main := by
  have P1 : ∀ (g n N g' n' : ℕ) (ms : List ℕ),
      2 < 2 * g + n →
      (∀ m ∈ ms, 2 ≤ m) →
      SatisfiesRH g n N g' n' ms →
      (1 : ℚ) / 42 ≤ negOrbEuler g' n' ms ∧ N ≤ 42 * negEuler g n := by
    intro g n N g' n' ms hgn hm hRH
    obtain ⟨hv, hNv⟩ := W15h_part1 g n N g' n' ms hgn hm hRH
    have hb := (W15h_bound g' n' ms hm hv).1
    refine ⟨hb, ?_⟩
    have hN : (0 : ℚ) ≤ N := by positivity
    have : (N : ℚ) ≤ 42 * negEuler g n := by
      rw [← hNv]
      nlinarith
    exact_mod_cast this
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro g n N g' n' ms hn' hgn hm hRH
    obtain ⟨hv, hNv⟩ := W15h_part1 g n N g' n' ms hgn hm hRH
    have hb := (W15h_bound g' n' ms hm hv).2 hn'
    refine ⟨hb, ?_⟩
    have hN : (0 : ℚ) ≤ N := by positivity
    have : (N : ℚ) ≤ 6 * negEuler g n := by
      rw [← hNv]
      nlinarith
    exact_mod_cast this
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · norm_num [negOrbEuler, coneContrib]
    · norm_num [SatisfiesRH, negOrbEuler, coneContrib]
    · norm_num [negOrbEuler, coneContrib]
    · norm_num [SatisfiesRH, negOrbEuler, coneContrib]
    · norm_num [SatisfiesRH, negOrbEuler, coneContrib]
    · intro g n N N_ext g' n' ms hgn hm hRH hext
      have := (P1 g n N g' n' ms hgn hm hRH).2
      omega
    · norm_num [negEuler]
  · intro g N g' ms ds hds
    have key := W15h_sum N ds hds
    have happ : coneContrib (ms ++ ds) = coneContrib ms + coneContrib ds := by
      simp [coneContrib, List.map_append, List.sum_append]
    unfold SatisfiesRH negOrbEuler
    rw [happ, key]
    push_cast
    constructor <;> intro h <;> linarith
