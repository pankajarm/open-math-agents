import OMAStatements.S_mo_308666_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_308666_c2

private theorem avoid {Ω : Type} (P : Law Ω) (x : ℝ) (S J : Ω → ℝ)
    (hb : ∀ w, S w ≤ x) (hc : ∀ a b, 0 ≤ a → a ≤ b →
      P.p (band S 0 b) = P.p (band S 0 a) + P.p (band S a b))
    (h : small P S J) :
    P.p (fun w => 0 < S w ∧ J w = S w) = 0 := by
  let A := fun w => 0 < S w ∧ J w = S w
  have bound (ε : ℝ) (hε : 0 < ε) : P.p A ≤ ε := by
    obtain ⟨δ,hδ,hs⟩ := h ε hε
    let B := fun (b : ℝ) w => band S 0 b w ∧ J w = S w
    have partition (n : ℕ) :
        P.p (B (n*δ)) ≤ ε * P.p (band S 0 (n*δ)) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero,zero_mul]
        have hempty : P.p (B 0) ≤ P.p (fun _ => False) := by
          apply P.mono
          intro w hw
          exact (not_lt.mpr hw.1.2) hw.1.1
        rw [P.zero] at hempty
        exact hempty.trans (mul_nonneg hε.le (P.bound _).1)
      | succ n ih =>
        rw [Nat.cast_succ, add_mul,one_mul]
        have ha : 0 ≤ (n:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
        rw [hc _ _ ha (by linarith), mul_add]
        refine le_trans (P.split _ (B (n*δ))
          (fun w => band S (n*δ) (n*δ+δ) w ∧ band J (n*δ) (n*δ+δ) w) ?_)
          (add_le_add ih (hs _ ha))
        intro w hw
        rcases le_or_gt (S w) (n*δ) with hn|hn
        · exact Or.inl ⟨⟨hw.1.1,hn⟩,hw.2⟩
        · right
          exact ⟨⟨hn,hw.1.2⟩,by unfold band; rw [hw.2]; exact ⟨hn,hw.1.2⟩⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (x/δ)
    have hx : x < n*δ := (div_lt_iff₀ hδ).mp hn
    have hA : P.p A ≤ P.p (B (n*δ)) :=
      P.mono _ _ (fun w a => ⟨⟨a.1, (hb w).trans hx.le⟩,a.2⟩)
    exact hA.trans ((partition n).trans (mul_le_of_le_one_right hε.le (P.bound _).2))
  change P.p A = 0
  have h0 := (P.bound A).1
  rcases eq_or_lt_of_le h0 with he|he
  · exact he.symm
  · have hbad := bound (P.p A / 2) (by linarith)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_308666_c2.main := by
  intro Ω P x hx S J L h0 hJ step hc hs ht
  have upper (n : ℕ) (w : Ω) : S n w ≤ x := by
    induction n with
    | zero => exact (h0 w).le
    | succ n ih => rw [step]; exact (sub_le_self _ (hJ n w).le).trans ih
  refine P.null _ (fun n w => 0 < S n w ∧ J n w = S n w)
    (fun n => avoid P x (S n) (J n) (upper n) (hc n) (hs n)) ?_
  rintro w ⟨t,hpos,hzero⟩
  obtain ⟨n,hn⟩ := ht t hpos w
  rw [hn] at hzero
  cases n with
  | zero => rw [h0] at hzero; exact (hx.ne' hzero).elim
  | succ n =>
    rw [step] at hzero
    have eq := sub_eq_zero.mp hzero
    exact ⟨n, by rw [eq]; exact hJ n w,eq.symm⟩
