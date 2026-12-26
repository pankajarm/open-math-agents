import OMAStatements.S_mo_64167
import Mathlib
namespace OMA_H_S
open OMA.S_mo_64167

lemma upd_self (a : Bids) (i : Coach) (b : Bool) (h : a i = b) :
    Function.update a i b = a := by
  subst h; exact Function.update_eq_self i a

lemma winner_congr (c : Seats) (a a' : Bids) : ∀ l : List Coach,
    (∀ k ∈ l, a k = a' k) → winner c a l = winner c a' l
  | [], _ => rfl
  | j :: l, h => by
    simp only [winner]
    rw [h j (by simp), winner_congr c a a' l (fun k hk => h k (by simp [hk]))]

lemma stage_mono {n m : ℕ} (G : Show n m) (i : Coach) (B : Rivals n m) (t : ℕ) (c : Seats)
    (s : Fin n) (b : Bool) (V V' : Fin m → Win → ℝ) (h : ∀ r w, V r w ≤ V' r w) :
    stage G i B t c s b V ≤ stage G i B t c s b V' := by
  unfold stage
  apply Finset.sum_le_sum
  intro r _
  dsimp only
  exact mul_le_mul_of_nonneg_left (by linarith [h r (winner c (Function.update (B t c s r) i b) (G.priority t c s r))]) (G.pos _ _ _ _)

lemma dp {n m : ℕ} (G : Show n m) (i : Coach) (B : Rivals n m) (P : Plan n)
    (hP : ∀ t c s, (P t c s = true → score G i B t c s (opt G i B t) false ≤ score G i B t c s (opt G i B t) true) ∧
      (P t c s = false → score G i B t c s (opt G i B t) true ≤ score G i B t c s (opt G i B t) false)) :
    optimal G i B P := by
  have lg : legal (follow P : Strategy n m) := by
    intro t c s h
    unfold follow
    split_ifs <;> simp
  refine ⟨lg, ?_⟩
  have key : ∀ T c s h, (∀ d : Strategy n m, legal d → play G i B d T c s h ≤ opt G i B T c s) ∧
      play G i B (follow P) T c s h = opt G i B T c s := by
    intro T
    induction T with
    | zero => intro c s h; exact ⟨fun d _ => by simp [play, opt], by simp [play, opt]⟩
    | succ t ih =>
      intro c s h
      constructor
      · intro d hd
        have hb : ∀ b, stage G i B t c s b (fun r w => play G i B d t (afterWin c w) (G.next t c s r w) ((c,s,r,b,w)::h)) ≤ score G i B t c s (opt G i B t) b :=
          fun b => stage_mono G i B t c s b _ _ (fun r w => (ih _ _ _).1 d hd)
        have hp := hd t c s h
        have m0 : score G i B t c s (opt G i B t) false ≤ opt G i B (t+1) c s := by
          simp only [opt]; exact le_max_left _ _
        have m1 : score G i B t c s (opt G i B t) true ≤ opt G i B (t+1) c s := by
          simp only [opt]; exact le_max_right _ _
        simp only [play]
        have h0 := mul_le_mul_of_nonneg_left (hb false) (show 0 ≤ 1 - d t c s h by linarith [hp.2])
        have h1 := mul_le_mul_of_nonneg_left (hb true) hp.1
        nlinarith [mul_le_mul_of_nonneg_left m0 (show 0 ≤ 1 - d t c s h by linarith [hp.2]), mul_le_mul_of_nonneg_left m1 hp.1]
      · have e : ∀ b, stage G i B t c s b (fun r w => play G i B (follow P) t (afterWin c w) (G.next t c s r w) ((c,s,r,b,w)::h)) = score G i B t c s (opt G i B t) b := by
          intro b
          unfold score
          congr 1
          funext r w
          exact (ih _ _ _).2
        simp only [play]
        rw [e, e]
        have hh := hP t c s
        cases hPv : P t c s
        · have := hh.2 hPv
          simp only [follow, hPv, opt]
          simp [max_eq_left this]
        · have := hh.1 hPv
          simp only [follow, hPv, opt]
          simp [max_eq_right this]
  intro d hd T c s h
  rw [(key T c s h).2]
  exact (key T c s h).1 d hd

lemma K (c : Seats) (u : Win → Coach → ℝ) (i : Coach) : ∀ l : List Coach, l.Nodup → i ∈ l →
    ∀ a, a = offer c u l →
    (a i = true → u (winner c (Function.update a i false) l) i ≤ u (winner c a l) i) ∧
    (a i = false → u (winner c (Function.update a i true) l) i ≤ u (winner c a l) i)
  | [], _, hi, _, _ => by simp at hi
  | j :: l, hnd, hi, a, ha => by
    have hjl : j ∉ l := (List.nodup_cons.1 hnd).1
    have hl : l.Nodup := (List.nodup_cons.1 hnd).2
    set a' := offer c u l with ha'
    have hadef : a = Function.update a' j (decide (0 < c j ∧ u (winner c a' l) j ≤ u (some j) j)) := by
      rw [ha]; rfl
    have agree : ∀ k ∈ l, a k = a' k := by
      intro k hk
      rw [hadef]
      exact Function.update_of_ne (by rintro rfl; exact hjl hk) _ _
    have hwl : winner c a l = winner c a' l := winner_congr c a a' l agree
    rcases List.mem_cons.1 hi with hij | hil
    · subst hij
      have hdev : ∀ b : Bool, winner c (Function.update a' i b) (i :: l) =
          if 0 < c i ∧ b = true then some i else winner c a' l := by
        intro b
        simp only [winner, Function.update_self]
        rw [winner_congr c (Function.update a' i b) a' l
          (fun k hk => Function.update_of_ne (by rintro rfl; exact hjl hk) _ _)]
      have hA : winner c a (i :: l) = winner c (Function.update a' i (decide (0 < c i ∧ u (winner c a' l) i ≤ u (some i) i))) (i :: l) := by
        rw [← hadef]
      have hu : ∀ b : Bool, Function.update a i b = Function.update a' i b := by
        intro b; rw [hadef, Function.update_idem]
      rw [hu, hu, hA, hdev, hdev]
      rw [hadef, Function.update_self]
      by_cases hE : 0 < c i ∧ u (winner c a' l) i ≤ u (some i) i
      · have hd : decide (0 < c i ∧ u (winner c a' l) i ≤ u (some i) i) = true := decide_eq_true hE
        rw [hd]
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [if_neg (by simp), if_pos ⟨hE.1, rfl⟩]
        exact hE.2
      · have hd : decide (0 < c i ∧ u (winner c a' l) i ≤ u (some i) i) = false := decide_eq_false hE
        rw [hd]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [hdev true, if_neg (show ¬ (0 < c i ∧ false = true) by simp)]
        by_cases hc : 0 < c i
        · rw [if_pos ⟨hc, rfl⟩]
          have : ¬ u (winner c a' l) i ≤ u (some i) i := fun h => hE ⟨hc, h⟩
          exact le_of_lt (not_le.1 this)
        · rw [if_neg (by simp [hc])]
    · have hij : i ≠ j := by rintro rfl; exact hjl hil
      have hai : a i = a' i := agree i hil
      have hjj : a j = decide (0 < c j ∧ u (winner c a' l) j ≤ u (some j) j) := by
        rw [hadef, Function.update_self]
      have hdv : ∀ b : Bool, winner c (Function.update a i b) (j :: l) =
          if 0 < c j ∧ a j = true then some j else winner c (Function.update a' i b) l := by
        intro b
        simp only [winner]
        rw [Function.update_of_ne (Ne.symm hij)]
        congr 1
        apply winner_congr
        intro k hk
        by_cases hki : k = i
        · subst hki; simp
        · rw [Function.update_of_ne hki, Function.update_of_ne hki]; exact agree k hk
      have hw : winner c a (j :: l) = if 0 < c j ∧ a j = true then some j else winner c a' l := by
        simp only [winner]; rw [hwl]
      by_cases hg : 0 < c j ∧ a j = true
      · rw [hdv, hdv, hw]
        simp only [if_pos hg]
        exact ⟨fun _ => le_refl _, fun _ => le_refl _⟩
      · rw [hdv, hdv, hw]
        simp only [if_neg hg]
        have := K c u i l hl hil a' rfl
        rw [hai]
        exact this

lemma Fform {n m : ℕ} (G : Show n m) (L : Orders n)
    (hpr : ∀ t c s r, G.priority t c s r = L t c s) (i : Coach) (t : ℕ)
    (ih : ∀ c s, opt G i (profile G L) t c s = backward G L t c s i) (c : Seats) (s : Fin n)
    (b : Bool) :
    score G i (profile G L) t c s (opt G i (profile G L) t) b =
      returns G t c s (backward G L t) (winner c (Function.update (offer c (returns G t c s (backward G L t)) (L t c s)) i b) (L t c s)) i := by
  unfold score stage
  rw [returns]
  apply Finset.sum_congr rfl
  intro r _
  simp only [profile, hpr, ih]

lemma hmem {n m : ℕ} (G : Show n m) (L : Orders n)
    (hpr : ∀ t c s r, G.priority t c s r = L t c s) (i : Coach) (t : ℕ) (c : Seats) (s : Fin n) :
    i ∈ L t c s := by
  have h1 := G.total t c s
  have : Nonempty (Fin m) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at h1
  obtain ⟨r⟩ := this
  have := (G.ranking t c s r).mem_iff (a := i)
  rw [hpr] at this
  exact this.2 (List.mem_finRange i)

lemma optEq {n m : ℕ} (G : Show n m) (L : Orders n)
    (hpr : ∀ t c s r, G.priority t c s r = L t c s) (hnd : ∀ t c s, (L t c s).Nodup)
    (i : Coach) : ∀ t c s, opt G i (profile G L) t c s = backward G L t c s i := by
  intro t
  induction t with
  | zero => intro c s; simp [opt, backward]
  | succ t ih =>
    intro c s
    have hK := K c (returns G t c s (backward G L t)) i (L t c s) (hnd t c s) (hmem G L hpr i t c s) _ rfl
    simp only [opt, backward]
    rw [Fform G L hpr i t ih, Fform G L hpr i t ih]
    cases hai : offer c (returns G t c s (backward G L t)) (L t c s) i
    · have e := upd_self _ i _ hai
      rw [e]
      exact max_eq_left (hK.2 hai)
    · have e := upd_self _ i _ hai
      rw [e]
      exact max_eq_right (hK.1 hai)

end OMA_H_S

open OMA.S_mo_64167 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_64167.main := by
  intro n m G
  refine ⟨fun i B => dp G i B (response G i B) (fun t c s => ⟨fun h => ?_, fun h => ?_⟩), fun L hpr hnd i => ?_⟩
  · simpa [response] using h
  · have : ¬ (score G i B t c s (opt G i B t) false ≤ score G i B t c s (opt G i B t) true) := by
      simpa [response] using h
    exact le_of_lt (not_le.1 this)
  · refine dp G i (profile G L) (chosen G L i) (fun t c s => ?_)
    have hK := K c (returns G t c s (backward G L t)) i (L t c s) (hnd t c s) (hmem G L hpr i t c s) _ rfl
    have ih := optEq G L hpr hnd i t
    rw [Fform G L hpr i t ih, Fform G L hpr i t ih]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e := upd_self (offer c (returns G t c s (backward G L t)) (L t c s)) i true h
      rw [e]; exact hK.1 h
    · have e := upd_self (offer c (returns G t c s (backward G L t)) (L t c s)) i false h
      rw [e]; exact hK.2 h
