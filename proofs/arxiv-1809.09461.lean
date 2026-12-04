import OMAStatements.S_arxiv_1809_09461
import Mathlib

namespace OMA.W235

noncomputable def yy (γ : ℚ) (n : ℕ) : ℚ := (fun y : ℚ => y ^ 2 + γ)^[n] 0

theorem yy_zero (γ : ℚ) : yy γ 0 = 0 := rfl

theorem yy_succ (γ : ℚ) (n : ℕ) : yy γ (n + 1) = yy γ n ^ 2 + γ := by
  unfold yy
  rw [Function.iterate_succ_apply']

theorem not_finite_of_inj (γ : ℚ) (h : Function.Injective (fun n => yy γ (n + 1))) :
    ¬ (Set.range (yy γ)).Finite := by
  intro hf
  apply Set.infinite_range_of_injective h
  refine hf.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, rfl⟩

theorem finite_iff_int (c : ℤ) :
    (Set.range (yy (c : ℚ))).Finite ↔ (c = 0 ∨ c = -1 ∨ c = -2) := by
  constructor
  · intro hf
    by_contra hc
    rcases (show 1 ≤ c ∨ c ≤ -3 by omega) with h1 | h1
    · apply not_finite_of_inj _ _ hf
      have hc1 : (1 : ℚ) ≤ c := by exact_mod_cast h1
      have : StrictMono (yy (c : ℚ)) := by
        apply strictMono_nat_of_lt_succ
        intro n
        rw [yy_succ]
        nlinarith [sq_nonneg (yy (c : ℚ) n - 1)]
      exact fun a b hab => Nat.succ_injective (this.injective hab)
    · apply not_finite_of_inj _ _ hf
      have hc1 : (c : ℚ) ≤ -3 := by exact_mod_cast h1
      have key : ∀ n, -(c : ℚ) ≤ |yy (c : ℚ) (n + 1)| := by
        intro n
        induction n with
        | zero =>
          rw [yy_succ, yy_zero]
          simp [abs_of_neg (show (c : ℚ) < 0 by linarith)]
        | succ n ih =>
          rw [yy_succ (c : ℚ) (n + 1)]
          have hs := sq_abs (yy (c : ℚ) (n + 1))
          set t := |yy (c : ℚ) (n + 1)|
          have : 0 ≤ yy (c : ℚ) (n + 1) ^ 2 + c := by nlinarith
          rw [abs_of_nonneg this]
          nlinarith
      have : StrictMono (fun n => |yy (c : ℚ) (n + 1)|) := by
        apply strictMono_nat_of_lt_succ
        intro n
        have ih := key n
        rw [yy_succ (c : ℚ) (n + 1)]
        have hs := sq_abs (yy (c : ℚ) (n + 1))
        set t := |yy (c : ℚ) (n + 1)|
        have : 0 ≤ yy (c : ℚ) (n + 1) ^ 2 + c := by nlinarith
        rw [abs_of_nonneg this]
        nlinarith
      intro a b hab
      exact this.injective (by simp only [hab])
  · intro hc
    rcases hc with rfl | rfl | rfl
    · refine (Set.finite_singleton (0 : ℚ)).subset ?_
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [yy_succ]; rw [Set.mem_singleton_iff] at ih ⊢; rw [ih]; simp
    · refine (show ({0, -1} : Set ℚ).Finite by simp).subset ?_
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => simp [yy_zero]
      | succ n ih =>
        rw [yy_succ]
        rcases ih with h | h <;> rw [h] <;> norm_num
    · refine (show ({0, -2, 2} : Set ℚ).Finite by simp).subset ?_
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => simp [yy_zero]
      | succ n ih =>
        rw [yy_succ]
        rcases ih with h | h | h <;> rw [h] <;> norm_num

theorem infinite_of_val (γ : ℚ) (hγ : padicValRat 2 γ = -2) (hγ0 : γ ≠ 0) :
    ¬ (Set.range (yy γ)).Finite := by
  apply not_finite_of_inj
  have key : ∀ n, yy γ (n + 1) ≠ 0 ∧ padicValRat 2 (yy γ (n + 1)) ≤ -2 ∧
      padicValRat 2 (yy γ (n + 2)) = 2 * padicValRat 2 (yy γ (n + 1)) := by
    have step : ∀ y : ℚ, y ≠ 0 → padicValRat 2 y ≤ -2 →
        y ^ 2 + γ ≠ 0 ∧ padicValRat 2 (y ^ 2 + γ) = 2 * padicValRat 2 y := by
      intro y hy hv
      have h2 : padicValRat 2 (y ^ 2) = 2 * padicValRat 2 y := by
        rw [padicValRat.pow]; norm_num
      have hlt : padicValRat 2 (y ^ 2) < padicValRat 2 γ := by rw [h2, hγ]; omega
      have hne : y ^ 2 + γ ≠ 0 := by
        intro h
        have : y ^ 2 = -γ := by linarith
        rw [this, padicValRat.neg] at hlt
        exact lt_irrefl _ hlt
      refine ⟨hne, ?_⟩
      rw [padicValRat.add_eq_of_lt hne (pow_ne_zero 2 hy) hγ0 hlt, h2]
    intro n
    induction n with
    | zero =>
      have h1 : yy γ 1 = γ := by rw [yy_succ, yy_zero]; ring
      have := step γ hγ0 (by rw [hγ])
      refine ⟨by rw [h1]; exact hγ0, by rw [h1, hγ], ?_⟩
      rw [yy_succ γ 1, h1]; exact this.2
    | succ n ih =>
      obtain ⟨h0, hv, he⟩ := ih
      have s1 := step _ h0 hv
      rw [← yy_succ] at s1
      have hv' : padicValRat 2 (yy γ (n + 2)) ≤ -2 := by rw [he]; omega
      have s2 := step _ s1.1 hv'
      rw [← yy_succ] at s2
      exact ⟨s1.1, hv', s2.2⟩
  have hanti : StrictAnti (fun n => padicValRat 2 (yy γ (n + 1))) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    obtain ⟨_, hv, he⟩ := key n
    show padicValRat 2 (yy γ (n + 2)) < padicValRat 2 (yy γ (n + 1))
    rw [he]; omega
  intro a b hab
  exact hanti.injective (by simp only at hab; simp only [hab])

theorem orbit_eq (b d : ℤ) (n : ℕ) :
    (OMA.S_arxiv_1809_09461.quadratic b d)^[n] (-(b : ℚ) / 2) =
      yy ((d : ℚ) - (b : ℚ) ^ 2 / 4 + (b : ℚ) / 2) n - (b : ℚ) / 2 := by
  induction n with
  | zero => simp only [Function.iterate_zero, id, yy_zero]; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, yy_succ]
    unfold OMA.S_arxiv_1809_09461.quadratic
    ring

theorem range_finite_iff (b d : ℤ) :
    (Set.range (fun n : ℕ => ((OMA.S_arxiv_1809_09461.quadratic b d)^[n]) (-(b : ℚ) / 2))).Finite ↔
      (Set.range (yy ((d : ℚ) - (b : ℚ) ^ 2 / 4 + (b : ℚ) / 2))).Finite := by
  have : Set.range (fun n : ℕ => ((OMA.S_arxiv_1809_09461.quadratic b d)^[n]) (-(b : ℚ) / 2)) =
      (fun y => y - (b : ℚ) / 2) '' Set.range (yy ((d : ℚ) - (b : ℚ) ^ 2 / 4 + (b : ℚ) / 2)) := by
    rw [← Set.range_comp]
    congr 1
    funext n
    exact orbit_eq b d n
  rw [this]
  exact Set.finite_image_iff (fun x _ y _ h => by simpa using h)

end OMA.W235

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_09461.main := by
  intro b d
  rw [OMA.W235.range_finite_iff]
  constructor
  · intro hf
    rcases Int.even_or_odd b with ⟨a, ha⟩ | ⟨k, hk⟩
    · have hγ : (d : ℚ) - (b : ℚ) ^ 2 / 4 + (b : ℚ) / 2 = ((d - a ^ 2 + a : ℤ) : ℚ) := by
        rw [ha]; push_cast; ring
      rw [hγ, OMA.W235.finite_iff_int] at hf
      refine ⟨a, d - a ^ 2 + a, hf, fun x => ?_⟩
      unfold OMA.S_arxiv_1809_09461.quadratic
      rw [ha]; push_cast; ring
    · exfalso
      refine OMA.W235.infinite_of_val _ ?_ ?_ hf
      · have hM : (d : ℚ) - (b : ℚ) ^ 2 / 4 + (b : ℚ) / 2 =
            ((2 * (2 * d - 2 * k ^ 2) + 1 : ℤ) : ℚ) / ((2 : ℚ) ^ 2) := by
          rw [hk]; push_cast; ring
        have hodd : ¬ (2 : ℤ) ∣ 2 * (2 * d - 2 * k ^ 2) + 1 := by omega
        have hne' : (2 * (2 * d - 2 * k ^ 2) + 1 : ℤ) ≠ 0 := by omega
        have hne : ((2 * (2 * d - 2 * k ^ 2) + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hne'
        have h2v : padicValRat 2 (2 : ℚ) = 1 := by
          simpa using padicValRat.self (p := 2) (by norm_num)
        rw [hM, padicValRat.div hne (by norm_num), padicValRat.pow, padicValRat.of_int,
          padicValInt.eq_zero_of_not_dvd hodd, h2v]
        norm_num
      · have hM : (d : ℚ) - (b : ℚ) ^ 2 / 4 + (b : ℚ) / 2 =
            ((2 * (2 * d - 2 * k ^ 2) + 1 : ℤ) : ℚ) / 4 := by
          rw [hk]; push_cast; ring
        have hodd : (2 * (2 * d - 2 * k ^ 2) + 1 : ℤ) ≠ 0 := by omega
        rw [hM]
        exact div_ne_zero (by exact_mod_cast hodd) (by norm_num)
  · rintro ⟨a, c, hc, h⟩
    have h0 := h 0
    have h1 := h 1
    unfold OMA.S_arxiv_1809_09461.quadratic at h0 h1
    have hb : (b : ℚ) = 2 * a := by linarith
    have hb' : b = 2 * a := by exact_mod_cast hb
    have hγ : (d : ℚ) - (b : ℚ) ^ 2 / 4 + (b : ℚ) / 2 = (c : ℚ) := by
      rw [hb]; nlinarith
    rw [hγ, OMA.W235.finite_iff_int]
    exact hc
