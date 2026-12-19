import OMAStatements.S_mo_269876
import Mathlib

namespace OMA.W3014

open OMA.S_mo_269876 Finset

section general

variable {S G : Type}

lemma like_cons (Q : Predictor S) (i : S) (h : List S) :
    like Q (i :: h) = like Q h * Q h i := rfl

lemma like_nonneg (Q : Predictor S) (hQ : ∀ h i, 0 ≤ Q h i) : ∀ h, 0 ≤ like Q h
  | [] => by simp [like]
  | i :: h => by rw [like_cons]; exact mul_nonneg (like_nonneg Q hQ h) (hQ h i)

lemma valid_nonneg [Fintype S] {Q : Predictor S} (hQ : Valid Q) : ∀ h i, 0 ≤ Q h i :=
  fun h i => (hQ h).1 i

lemma like_sum [Fintype S] {Q : Predictor S} (hQ : Valid Q) (h : List S) :
    ∑ i, like Q (i :: h) = like Q h := by
  simp only [like_cons, ← Finset.mul_sum, (hQ h).2, mul_one]

lemma mix_row [Fintype S] [Fintype G] (K : G → Kernel S) (w : S → G → ℝ)
    (hK : ∀ g, MatrixLaw (K g)) (i : S) (hw : Row (w i)) : Row (mix K w i) := by
  constructor
  · intro j
    exact Finset.sum_nonneg (fun g _ => mul_nonneg (hw.1 g) ((hK g i).1 j))
  · simp only [mix]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hK _ i).2, mul_one, hw.2]

lemma observed_valid [Fintype S] [Fintype G] (π : S → ℝ) (K : G → Kernel S)
    (W : List S → S → G → ℝ) (hπ : Row π) (hK : ∀ g, MatrixLaw (K g))
    (hW : ∀ h i, Row (W h i)) : Valid (observed π K W) := by
  intro h
  cases h with
  | nil => exact hπ
  | cons i h => exact mix_row K (W h) hK i (hW h i)

theorem part1 (S G : Type) [Fintype S] [Fintype G] (π : S → ℝ) (K : G → Kernel S)
    (W : List S → S → G → ℝ) (hπ : Row π) (hK : ∀ g, MatrixLaw (K g))
    (hW : ∀ h i, Row (W h i)) :
    Valid (observed π K W) ∧
      (∀ P, Follows (observed π K W) P ↔
        ∀ h i, 0 < like (observed π K W) (i::h) → mix K (W h) i = P i) ∧
      (∀ w, (∀ h, W h = w) → MatrixLaw (mix K w) ∧
        Follows (observed π K W) (mix K w)) := by
  have hV := observed_valid π K W hπ hK hW
  have hnn := like_nonneg _ (valid_nonneg hV)
  refine ⟨hV, ?_, ?_⟩
  · intro P
    constructor
    · intro hF h i hpos
      funext j
      have e1 := hF h i j
      rw [like_cons (observed π K W) j (i :: h)] at e1
      have e2 : observed π K W (i :: h) j = mix K (W h) i j := rfl
      rw [e2] at e1
      exact mul_left_cancel₀ (ne_of_gt hpos) e1
    · intro hc h i j
      rw [like_cons (observed π K W) j (i :: h)]
      have e2 : observed π K W (i :: h) j = mix K (W h) i j := rfl
      rw [e2]
      rcases lt_or_eq_of_le (hnn (i :: h)) with hpos | hz
      · rw [hc h i hpos]
      · rw [← hz]; simp
  · intro w hw
    refine ⟨fun i => mix_row K w hK i (by rw [← hw []]; exact hW [] i), ?_⟩
    intro h i j
    rw [like_cons (observed π K W) j (i :: h)]
    have e2 : observed π K W (i :: h) j = mix K (W h) i j := rfl
    rw [e2, hw h]

end general

section krylov

variable {S : Type}

lemma state_cons {d : ℕ} (v : Fin d → ℝ) (T : S → Module.End ℝ (Fin d → ℝ)) (i : S)
    (h : List S) : state v T (i :: h) = T i (state v T h) := rfl

lemma krylov {d : ℕ} (v : Fin d → ℝ) (T : S → Module.End ℝ (Fin d → ℝ)) (h : List S) :
    state v T h ∈ Submodule.span ℝ {x | ∃ h' : List S, h'.length < d ∧ state v T h' = x} := by
  classical
  let W : ℕ → Submodule ℝ (Fin d → ℝ) := fun n =>
    Submodule.span ℝ {x | ∃ h' : List S, h'.length < n ∧ state v T h' = x}
  have mono : Monotone W := by
    intro a b hab
    apply Submodule.span_mono
    rintro x ⟨h', hl, rfl⟩
    exact ⟨h', lt_of_lt_of_le hl hab, rfl⟩
  have mem : ∀ h' : List S, state v T h' ∈ W (h'.length + 1) := fun h' =>
    Submodule.subset_span ⟨h', Nat.lt_succ_self _, rfl⟩
  have step : ∀ n, W (n+1) ≤ W n → W (n+2) ≤ W (n+1) := by
    intro n hn
    rw [Submodule.span_le]
    rintro x ⟨h', hl, rfl⟩
    cases h' with
    | nil => exact Submodule.subset_span ⟨[], Nat.succ_pos _, rfl⟩
    | cons i t =>
      have ht : state v T t ∈ W n :=
        hn (Submodule.subset_span ⟨t, by simp at hl; omega, rfl⟩)
      have hmap : (W n).map (T i) ≤ W (n+1) := by
        rw [Submodule.map_span_le]
        rintro y ⟨t', ht', rfl⟩
        exact Submodule.subset_span ⟨i :: t', by simp; omega, rfl⟩
      rw [state_cons]
      exact hmap ⟨_, ht, rfl⟩
  have stab : ∀ n, W (n+1) ≤ W n → ∀ m, W (n + m) ≤ W n := by
    intro n hn m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have key : ∀ m', W (n + m' + 1) ≤ W (n + m') := by
        intro m'
        induction m' with
        | zero => simpa using hn
        | succ m' ih' => exact step (n + m') ih'
      exact le_trans (key m) ih
  have hex : ∃ n, n ≤ d ∧ W (n+1) ≤ W n := by
    by_contra hcon
    push Not at hcon
    have hr : ∀ n, n ≤ d + 1 → n ≤ Module.finrank ℝ (W n) := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hlt : W n < W (n+1) :=
          lt_of_le_of_ne (mono (Nat.le_succ n)) (fun heq => hcon n (by omega) (heq ▸ le_refl _))
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := ih (by omega)
        omega
    have h1 := hr (d+1) le_rfl
    have h2 := Submodule.finrank_le (W (d+1))
    simp at h2
    omega
  obtain ⟨n, hnd, hn⟩ := hex
  have h1 : W (h.length + 1) ≤ W n := le_trans (mono (by omega)) (stab n hn (h.length + 1))
  exact mono hnd (h1 (mem h))

theorem part2 (S : Type) (Q : Predictor S) (P : Kernel S) (d : ℕ) (hL : LinearLaw d Q) :
    (Follows Q P ↔ ∀ h : List S, h.length < d → ∀ i j,
        like Q (j::i::h) = like Q (i::h) * P i j) := by
  constructor
  · intro hF h _ i j
    exact hF h i j
  · intro hc h i j
    obtain ⟨v, T, l, hl⟩ := hL
    let ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ := l ∘ₗ (T j) ∘ₗ (T i) - P i j • (l ∘ₗ (T i))
    have hψ : ∀ h' : List S, ψ (state v T h') = like Q (j::i::h') - P i j * like Q (i::h') := by
      intro h'
      rw [hl (j::i::h'), hl (i::h')]
      simp only [state_cons]
      simp [ψ]
    have hspan : Submodule.span ℝ {x | ∃ h' : List S, h'.length < d ∧ state v T h' = x}
        ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]
      rintro x ⟨h', hl', rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker]
      rw [hψ, hc h' hl' i j]
      ring
    have := hspan (krylov v T h)
    rw [LinearMap.mem_ker, hψ] at this
    linarith

end krylov

section part3

variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def F (P : Kernel S) (h : List S) : ℝ := ∏ i, ∏ j, P i j ^ visits h i j

lemma visits_cons2 (j i : S) (h : List S) (a b : S) :
    visits (j :: i :: h) a b = visits (i :: h) a b + if a = i ∧ b = j then 1 else 0 := by
  simp [visits]

lemma F_cons2 (P : Kernel S) (j i : S) (h : List S) :
    F P (j :: i :: h) = F P (i :: h) * P i j := by
  simp only [F, visits_cons2, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.prod_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma like_markov (π : S → ℝ) (hπ : Row π) (h : List S) :
    ∃ c, 0 ≤ c ∧ c ≤ 1 ∧ ∀ P : Kernel S, like (markov π P) h = c * F P h := by
  induction h with
  | nil => exact ⟨1, zero_le_one, le_rfl, fun P => by simp [like, F, visits]⟩
  | cons j t ih =>
    cases t with
    | nil =>
      refine ⟨π j, hπ.1 j, ?_, fun P => ?_⟩
      · calc π j = ∑ i ∈ {j}, π i := by simp
          _ ≤ ∑ i, π i := Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun i _ _ => hπ.1 i)
          _ = 1 := hπ.2
      · simp [like, markov, F, visits]
    | cons i h' =>
      obtain ⟨c, hc0, hc1, hc⟩ := ih
      refine ⟨c, hc0, hc1, fun P => ?_⟩
      rw [like_cons, hc P, F_cons2]
      have : markov π P (i :: h') j = P i j := rfl
      rw [this]
      ring

lemma gibbs (p : S → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (n : S → ℕ)
    (hN : (∑ b, (n b : ℝ)) ≠ 0) :
    ∏ j, p j ^ n j ≤ ∏ j, ((n j : ℝ) / (∑ b, (n b : ℝ))) ^ n j := by
  set N : ℝ := ∑ b, (n b : ℝ) with hNdef
  have hNpos : 0 < N :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun b _ => Nat.cast_nonneg _)) (Ne.symm hN)
  have hR : 0 ≤ ∏ j, ((n j : ℝ) / N) ^ n j :=
    Finset.prod_nonneg (fun j _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le) _)
  by_cases hz : ∃ j, 0 < n j ∧ p j = 0
  · obtain ⟨j, hj, hpj⟩ := hz
    have : ∏ j, p j ^ n j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hpj]; exact zero_pow (by omega))
    rw [this]; exact hR
  · push Not at hz
    let x : S → ℝ := fun j => if n j = 0 then 1 else p j * N / n j
    have hxpos : ∀ j, 0 < x j := by
      intro j; simp only [x]; split_ifs with h0
      · exact one_pos
      · have hnj : 0 < n j := Nat.pos_of_ne_zero h0
        have hpj : 0 < p j := lt_of_le_of_ne (hp0 j) (Ne.symm (hz j hnj))
        have : (0:ℝ) < n j := by exact_mod_cast hnj
        positivity
    have hsplit : ∀ j, p j ^ n j = ((n j : ℝ) / N) ^ n j * x j ^ n j := by
      intro j; simp only [x]; split_ifs with h0
      · simp [h0]
      · rw [← mul_pow]; congr 1
        have : (n j : ℝ) ≠ 0 := by exact_mod_cast h0
        field_simp
    have hprod : ∏ j, x j ^ n j ≤ 1 := by
      have hpos : 0 < ∏ j, x j ^ n j := Finset.prod_pos (fun j _ => pow_pos (hxpos j) _)
      rw [← Real.log_nonpos_iff hpos.le]
      rw [Real.log_prod (fun j _ => (pow_pos (hxpos j) _).ne')]
      simp only [Real.log_pow]
      have hle : ∀ j, (n j : ℝ) * Real.log (x j) ≤ p j * N - n j := by
        intro j
        by_cases h0 : n j = 0
        · simp [h0]; exact mul_nonneg (hp0 j) hNpos.le
        · have hnj : (0:ℝ) < n j := by exact_mod_cast Nat.pos_of_ne_zero h0
          have := Real.log_le_sub_one_of_pos (hxpos j)
          have hx : x j = p j * N / n j := by simp [x, h0]
          calc (n j : ℝ) * Real.log (x j) ≤ n j * (x j - 1) :=
                mul_le_mul_of_nonneg_left this hnj.le
            _ = p j * N - n j := by rw [hx]; field_simp
      calc ∑ j, (n j : ℝ) * Real.log (x j) ≤ ∑ j, (p j * N - n j) :=
            Finset.sum_le_sum (fun j _ => hle j)
        _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, ← hNdef]; ring
    calc ∏ j, p j ^ n j = (∏ j, ((n j : ℝ) / N) ^ n j) * ∏ j, x j ^ n j := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun j _ => hsplit j)
      _ ≤ (∏ j, ((n j : ℝ) / N) ^ n j) * 1 := mul_le_mul_of_nonneg_left hprod hR
      _ = _ := mul_one _

lemma empirical_row (h : List S) : MatrixLaw (empirical h) := by
  intro i
  constructor
  · intro j
    simp only [empirical]
    split_ifs <;> positivity
  · by_cases h0 : ∑ b, (visits h i b : ℝ) = 0
    · simp only [empirical, h0, if_true]
      simp
    · simp only [empirical, h0, if_false]
      rw [← Finset.sum_div]; exact div_self h0

theorem part3a (π : S → ℝ) (P : Kernel S) (hπ : Row π) (hP : MatrixLaw P) (h : List S) :
    MatrixLaw (empirical h) ∧ like (markov π P) h ≤ like (markov π (empirical h)) h ∧
      like (markov π (empirical h)) h ≤ fit h := by
  obtain ⟨c, hc0, hc1, hc⟩ := like_markov π hπ h
  have hE := empirical_row h
  have hFE : 0 ≤ F (empirical h) h :=
    Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => pow_nonneg ((hE i).1 j) _))
  refine ⟨hE, ?_, ?_⟩
  · rw [hc P, hc (empirical h)]
    apply mul_le_mul_of_nonneg_left _ hc0
    apply Finset.prod_le_prod
      (fun i _ => Finset.prod_nonneg (fun j _ => pow_nonneg ((hP i).1 j) _))
    intro i _
    by_cases h0 : ∑ b, (visits h i b : ℝ) = 0
    · have hz : ∀ b, visits h i b = 0 := by
        intro b
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun b _ => Nat.cast_nonneg (visits h i b))).1 h0 b (Finset.mem_univ b)
        exact_mod_cast this
      simp [hz]
    · have he : ∀ j, empirical h i j = (visits h i j : ℝ) / ∑ b, (visits h i b : ℝ) := by
        intro j; simp only [empirical]; rw [if_neg h0]
      simp only [he]
      exact gibbs (P i) (hP i).1 (hP i).2 (visits h i) h0
  · rw [hc (empirical h)]
    calc c * F (empirical h) h ≤ 1 * F (empirical h) h := mul_le_mul_of_nonneg_right hc1 hFE
      _ = fit h := by rw [one_mul]; rfl

noncomputable def anorm (R Q : Predictor S) (α : ℝ) : ℕ → List S → ℝ
  | 0, h => if fit h ≤ α * like Q h then 1 else 0
  | n+1, h => if fit h ≤ α * like Q h then 1 else ∑ i, R h i * anorm R Q α n (i::h)

lemma alarm_eq (R Q : Predictor S) (α : ℝ) :
    ∀ n h, alarm R Q α n h = like R h * anorm R Q α n h
  | 0, h => by simp only [alarm, anorm]; split_ifs <;> simp
  | n+1, h => by
    simp only [alarm, anorm]
    split_ifs
    · simp
    · simp only [alarm_eq R Q α n, like_cons, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring

lemma anorm_bounds (M Q : Predictor S) (α : ℝ) (hM : Valid M) :
    ∀ n h, 0 ≤ anorm M Q α n h ∧ anorm M Q α n h ≤ 1
  | 0, h => by simp only [anorm]; split_ifs <;> norm_num
  | n+1, h => by
    simp only [anorm]
    split_ifs
    · norm_num
    · constructor
      · exact Finset.sum_nonneg
          (fun i _ => mul_nonneg ((hM h).1 i) (anorm_bounds M Q α hM n (i::h)).1)
      · calc ∑ i, M h i * anorm M Q α n (i::h) ≤ ∑ i, M h i * 1 :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
              (anorm_bounds M Q α hM n (i::h)).2 ((hM h).1 i))
          _ = 1 := by simp [(hM h).2]

lemma anorm_tv (R M Q : Predictor S) (α ε : ℝ) (hR : Valid R) (hM : Valid M) (hε0 : 0 ≤ ε)
    (hε : ∀ h, (∑ i, max (R h i - M h i) 0) ≤ ε) :
    ∀ n h, anorm R Q α n h ≤ anorm M Q α n h + n * ε
  | 0, h => by simp [anorm]
  | n+1, h => by
    simp only [anorm]
    split_ifs
    · have : (0:ℝ) ≤ ((n+1 : ℕ) : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε0
      linarith
    · have ih := fun i => anorm_tv R M Q α ε hR hM hε0 hε n (i::h)
      have hb := fun i => anorm_bounds M Q α hM n (i::h)
      have key : ∀ i, R h i * anorm M Q α n (i::h) ≤
          M h i * anorm M Q α n (i::h) + max (R h i - M h i) 0 := by
        intro i
        have h1 := mul_nonneg (sub_nonneg.2 (le_max_left (R h i - M h i) 0)) (hb i).1
        have h2 := mul_nonneg (le_max_right (R h i - M h i) 0) (sub_nonneg.2 (hb i).2)
        nlinarith
      calc ∑ i, R h i * anorm R Q α n (i::h)
          ≤ ∑ i, R h i * (anorm M Q α n (i::h) + n * ε) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i) ((hR h).1 i))
        _ = ∑ i, R h i * anorm M Q α n (i::h) + n * ε := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hR h).2, one_mul]
        _ ≤ (∑ i, (M h i * anorm M Q α n (i::h) + max (R h i - M h i) 0)) + n * ε := by
            gcongr with i; exact key i
        _ ≤ ∑ i, M h i * anorm M Q α n (i::h) + ε + n * ε := by
            rw [Finset.sum_add_distrib]; linarith [hε h]
        _ = ∑ i, M h i * anorm M Q α n (i::h) + ((n+1 : ℕ) : ℝ) * ε := by
            push_cast; ring

lemma markov_valid (π : S → ℝ) (P : Kernel S) (hπ : Row π) (hP : MatrixLaw P) :
    Valid (markov π P) := by
  intro h
  cases h with
  | nil => exact hπ
  | cons i _ => exact hP i

lemma alarm_markov_le (π : S → ℝ) (P : Kernel S) (hπ : Row π) (hP : MatrixLaw P)
    (Q : Predictor S) (α : ℝ) (hQ : Valid Q) (hα : 0 ≤ α) :
    ∀ n h, alarm (markov π P) Q α n h ≤ α * like Q h
  | 0, h => by
    simp only [alarm]; split_ifs with hc
    · exact le_trans (le_trans (part3a π P hπ hP h).2.1 (part3a π P hπ hP h).2.2) hc
    · exact mul_nonneg hα (like_nonneg Q (valid_nonneg hQ) h)
  | n+1, h => by
    simp only [alarm]; split_ifs with hc
    · exact le_trans (le_trans (part3a π P hπ hP h).2.1 (part3a π P hπ hP h).2.2) hc
    · calc ∑ i, alarm (markov π P) Q α n (i :: h) ≤ ∑ i, α * like Q (i::h) :=
            Finset.sum_le_sum (fun i _ => alarm_markov_le π P hπ hP Q α hQ hα n (i::h))
        _ = α * like Q h := by rw [← Finset.mul_sum, like_sum hQ]

lemma like_le_pow (R M : Predictor S) (c : ℝ) (hR : ∀ h i, 0 ≤ R h i)
    (hM : ∀ h i, 0 ≤ M h i) (hc : 1 ≤ c) (hRM : ∀ h i, R h i ≤ c * M h i) :
    ∀ h, like R h ≤ c ^ h.length * like M h
  | [] => by simp [like]
  | i :: h => by
    rw [like_cons, like_cons, List.length_cons, pow_succ]
    have ih := like_le_pow R M c hR hM hc hRM h
    calc like R h * R h i ≤ (c ^ h.length * like M h) * (c * M h i) :=
          mul_le_mul ih (hRM h i) (hR h i)
            (mul_nonneg (pow_nonneg (by linarith) _) (like_nonneg M hM h))
      _ = c ^ h.length * c * (like M h * M h i) := by ring

lemma alarm_pow (R M Q : Predictor S) (α c : ℝ) (hR : ∀ h i, 0 ≤ R h i)
    (hM : ∀ h i, 0 ≤ M h i) (hc : 1 ≤ c) (hRM : ∀ h i, R h i ≤ c * M h i) :
    ∀ n h, alarm R Q α n h ≤ c ^ (h.length + n) * alarm M Q α n h
  | 0, h => by
    simp only [alarm, add_zero]; split_ifs
    · exact like_le_pow R M c hR hM hc hRM h
    · simp
  | n+1, h => by
    simp only [alarm]; split_ifs
    · calc like R h ≤ c ^ h.length * like M h := like_le_pow R M c hR hM hc hRM h
        _ ≤ c ^ (h.length + (n+1)) * like M h :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) (like_nonneg M hM h)
    · rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
      have := alarm_pow R M Q α c hR hM hc hRM n (i::h)
      rw [List.length_cons] at this
      calc _ ≤ c ^ (h.length + 1 + n) * alarm M Q α n (i::h) := this
        _ = c ^ (h.length + (n+1)) * alarm M Q α n (i::h) := by
          rw [show h.length + 1 + n = h.length + (n+1) by omega]

end part3

theorem part3 (S : Type) [Fintype S] [DecidableEq S] (π : S → ℝ) (P : Kernel S)
    (hπ : Row π) (hP : MatrixLaw P) :
    (∀ h, MatrixLaw (empirical h) ∧
        like (markov π P) h ≤ like (markov π (empirical h)) h ∧
        like (markov π (empirical h)) h ≤ fit h) ∧
      (∀ (Q : Predictor S) (α : ℝ) (N : ℕ), Valid Q → 0 ≤ α →
        alarm (markov π P) Q α N [] ≤ α ∧
        (∀ (R : Predictor S) (ε : ℝ), Valid R → 0 ≤ ε →
          (∀ h, (∑ i, max (R h i - markov π P h i) 0) ≤ ε) →
          alarm R Q α N [] ≤ α + N*ε) ∧
        ∀ (R : Predictor S) (c : ℝ), Valid R → 1 ≤ c →
          (∀ h i, R h i ≤ c * markov π P h i) →
          alarm R Q α N [] ≤ c^N * α) := by
  have hMv := markov_valid π P hπ hP
  refine ⟨fun h => part3a π P hπ hP h, ?_⟩
  intro Q α N hQ hα
  have hd : alarm (markov π P) Q α N [] ≤ α := by
    have := alarm_markov_le π P hπ hP Q α hQ hα N []
    simpa [like] using this
  refine ⟨hd, ?_, ?_⟩
  · intro R ε hR hε0 hε
    have h1 := anorm_tv R (markov π P) Q α ε hR hMv hε0 hε N []
    rw [alarm_eq] at hd ⊢
    simp only [like, one_mul] at hd ⊢
    linarith
  · intro R c hR hc hRM
    have h1 := alarm_pow R (markov π P) Q α c (valid_nonneg hR) (valid_nonneg hMv) hc hRM N []
    simp only [List.length_nil, zero_add] at h1
    calc alarm R Q α N [] ≤ c ^ N * alarm (markov π P) Q α N [] := h1
      _ ≤ c ^ N * α := mul_le_mul_of_nonneg_left hd (pow_nonneg (by linarith) _)


section part4

def rule (x y : Bool) : Bool := if x = y then !y else y

lemma alt_nil (i : Bool) : alternating [] i = 1/2 := rfl

lemma alt_one (x j : Bool) : alternating [x] j = 1/2 := by
  cases x <;> cases j <;> simp [alternating, observed, mix, phase, signal]

lemma alt_two (y x : Bool) (h : List Bool) (z : Bool) :
    alternating (y :: x :: h) z = if z = rule x y then 1 else 0 := by
  cases x <;> cases y <;> cases z <;> simp [alternating, observed, mix, phase, signal, rule]

lemma fair_row : Row fair := ⟨fun _ => by norm_num [fair], by simp [fair]⟩

lemma signal_law (g : Bool) : MatrixLaw (signal g) := by
  intro i
  constructor
  · intro j; simp only [signal]; split_ifs <;> norm_num
  · simp [signal]

lemma phase_row (h : List Bool) (i : Bool) : Row (phase h i) := by
  cases h with
  | nil => exact ⟨fun _ => by norm_num [phase], by simp [phase]⟩
  | cons a t =>
    constructor
    · intro g; simp only [phase]; split_ifs <;> norm_num
    · simp [phase]

lemma alt_valid : Valid alternating :=
  observed_valid fair signal phase fair_row signal_law phase_row

lemma like_alt_nonneg (h : List Bool) : 0 ≤ like alternating h :=
  like_nonneg _ (valid_nonneg alt_valid) h

lemma like_alt_pair (i j : Bool) : like alternating [j, i] = 1/4 := by
  rw [like_cons, like_cons, alt_one, alt_nil]
  simp [like]; norm_num

lemma like_alt_pos_rule (z y x : Bool) (h : List Bool)
    (hp : 0 < like alternating (z :: y :: x :: h)) :
    z = rule x y ∧ like alternating (z :: y :: x :: h) = like alternating (y :: x :: h) := by
  rw [like_cons, alt_two] at hp ⊢
  by_cases hz : z = rule x y
  · simp [hz]
  · simp [hz] at hp

lemma like_pos_tail (y : Bool) (h : List Bool) (hp : 0 < like alternating (y :: h)) :
    0 < like alternating h := by
  rw [like_cons] at hp
  rcases lt_or_eq_of_le (like_alt_nonneg h) with h1 | h1
  · exact h1
  · rw [← h1] at hp; simp at hp

lemma like_alt_quarter : ∀ h : List Bool, 2 ≤ h.length → 0 < like alternating h →
    like alternating h = 1/4
  | [], hl, _ => by simp at hl
  | [_], hl, _ => by simp at hl
  | [j, i], _, _ => like_alt_pair i j
  | z :: y :: x :: h, _, hp => by
    obtain ⟨_, he⟩ := like_alt_pos_rule z y x h hp
    rw [he]; rw [he] at hp
    exact like_alt_quarter (y :: x :: h) (by simp) hp

lemma four (p q a b : Bool) :
    ((if a = p ∧ b = q then 1 else 0) + (if a = q ∧ b = rule p q then 1 else 0) +
      (if a = rule p q ∧ b = rule q (rule p q) then 1 else 0) +
      (if a = rule q (rule p q) ∧ b = rule (rule p q) (rule q (rule p q)) then 1 else 0) : ℕ)
      = 1 := by
  cases p <;> cases q <;> cases a <;> cases b <;> decide

lemma visits_alt (k : ℕ) : ∀ h : List Bool, h.length = 4*k+1 → 0 < like alternating h →
    ∀ a b, visits h a b = k := by
  induction k with
  | zero =>
    intro h hl _ a b
    rcases h with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp at hl
    · rfl
    · simp at hl
  | succ k ih =>
    intro h hl hp a b
    rcases h with _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, t⟩⟩⟩⟩⟩
    all_goals (try (simp only [List.length_cons, List.length_nil] at hl; omega))
    have hl0 : (x0 :: t).length = 4*k+1 := by
      simp only [List.length_cons] at hl ⊢; omega
    obtain ⟨r4, e4⟩ := like_alt_pos_rule x4 x3 x2 (x1 :: x0 :: t) hp
    rw [e4] at hp
    obtain ⟨r3, e3⟩ := like_alt_pos_rule x3 x2 x1 (x0 :: t) hp
    rw [e3] at hp
    obtain ⟨r2, e2⟩ := like_alt_pos_rule x2 x1 x0 t hp
    rw [e2] at hp
    have hp0 := like_pos_tail x1 (x0 :: t) hp
    have hk := ih (x0 :: t) hl0 hp0 a b
    simp only [visits_cons2]
    rw [hk]
    subst r2; subst r3; subst r4
    have hf := four x0 x1 a b
    omega

lemma emp_alt (k : ℕ) (hk : 0 < k) (h : List Bool) (hv : ∀ a b, visits h a b = k) :
    empirical h = fun _ => fair := by
  funext i j
  simp only [empirical, hv, fair]
  have : (∑ _b : Bool, (k : ℝ)) = 2 * k := by simp
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [this, if_neg (by positivity)]
  field_simp

lemma fit_alt (k : ℕ) (h : List Bool) (he : empirical h = fun _ => fair)
    (hv : ∀ a b, visits h a b = k) : fit h = (1/2:ℝ)^(4*k) := by
  simp only [fit, he, hv, fair]
  simp only [Fintype.prod_bool]
  ring

lemma last_claim (k : ℕ) (hk : 0 < k) (h : List Bool) (hl : h.length = 4*k+1)
    (hp : 0 < like alternating h) :
    (∀ i j, visits h i j = k) ∧ empirical h = (fun _ => fair) ∧
      ∀ α : ℝ, 4 * (1/2:ℝ)^(4*k) ≤ α → fit h ≤ α * like alternating h := by
  have hv := visits_alt k h hl hp
  have he := emp_alt k hk h hv
  refine ⟨hv, he, fun α hα => ?_⟩
  rw [fit_alt k h he hv, like_alt_quarter h (by omega) hp]
  linarith

lemma alarm_alt (k : ℕ) (hk : 0 < k) (α : ℝ) (hα : 4 * (1/2:ℝ)^(4*k) ≤ α) :
    ∀ n h, h.length + n = 4*k+1 → alarm alternating alternating α n h = like alternating h
  | 0, h, hl => by
    simp only [alarm]
    rcases lt_or_eq_of_le (like_alt_nonneg h) with hp | hz
    · rw [if_pos ((last_claim k hk h (by omega) hp).2.2 α hα)]
    · rw [← hz]; split_ifs <;> rfl
  | n+1, h, hl => by
    simp only [alarm]
    split_ifs
    · rfl
    · rw [← like_sum alt_valid h]
      apply Finset.sum_congr rfl; intro i _
      exact alarm_alt k hk α hα n (i :: h) (by simp; omega)

theorem part4 : Valid alternating ∧ (∀ h i, Row (phase h i)) ∧
      Follows (observed fair signal (fun _ _ => fair)) (fun _ => fair) ∧
      (∀ i j, like alternating [j,i] = 1/4) ∧
      (¬ ∃ P, Follows alternating P) ∧
      (∀ (k : ℕ), 0 < k → ∀ α : ℝ, 4 * (1/2:ℝ)^(4*k) ≤ α →
        alarm alternating alternating α (4*k+1) [] = 1) ∧
      ∀ (k : ℕ), 0 < k → ∀ h : List Bool, h.length = 4*k+1 → 0 < like alternating h →
        (∀ i j, visits h i j = k) ∧ empirical h = (fun _ => fair) ∧
        ∀ α : ℝ, 4 * (1/2:ℝ)^(4*k) ≤ α → fit h ≤ α * like alternating h := by
  refine ⟨alt_valid, phase_row, ?_, like_alt_pair, ?_, ?_, last_claim⟩
  · have := (part1 Bool Bool fair signal (fun _ _ => fair) fair_row signal_law
      (fun _ _ => fair_row)).2.2 (fun _ => fair) (fun _ => rfl)
    have hm : mix signal (fun _ => fair) = fun _ => fair := by
      funext i j; cases i <;> cases j <;> simp [mix, signal, fair]
    rw [hm] at this; exact this.2
  · rintro ⟨P, hP⟩
    have e1 := hP [] false false
    have e2 := hP [false] false false
    rw [like_alt_pair] at e1
    rw [like_cons alternating false [false, false], alt_two, if_neg (by decide), mul_zero,
      like_alt_pair] at e2
    have h1 : like alternating [false] = 1/2 := by rw [like_cons, alt_nil]; simp [like]
    rw [h1] at e1
    linarith
  · intro k hk α hα
    have := alarm_alt k hk α hα (4*k+1) [] (by simp)
    rw [this]; rfl

end part4

end OMA.W3014

theorem OMA.solution : type_of% @OMA.S_mo_269876.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S G _ _ π K W hπ hK hW
    exact OMA.W3014.part1 S G π K W hπ hK hW
  · intro S Q P d hL
    exact OMA.W3014.part2 S Q P d hL
  · intro S _ _ π P hπ hP
    exact OMA.W3014.part3 S π P hπ hP
  · exact OMA.W3014.part4
