import OMAStatements.S_mo_441024
import Mathlib

namespace OMA_H_S
open OMA.S_mo_441024

lemma sq_smul' {d : ℕ} (r : ℝ) (x : Fin d → ℝ) : sqNorm (r • x) = r^2 * sqNorm x := by
  unfold sqNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp [mul_pow])

lemma sq_nn {d : ℕ} (x : Fin d → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

lemma sq_zero {d : ℕ} (x : Fin d → ℝ) (h : sqNorm x = 0) : x = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).1 h i (Finset.mem_univ i)
  simpa using this

lemma val {k m : ℕ} (c t : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ)) :
    morseFunc c (morseFlow t p) = c - Real.exp (4*t) * sqNorm p.1 + Real.exp (-(4*t)) * sqNorm p.2 := by
  unfold morseFunc morseFlow
  simp only [sq_smul', ← Real.exp_nat_mul]
  congr 3 <;> push_cast <;> ring_nf

lemma e1 : Filter.Tendsto (fun t : ℝ => Real.exp (2*t)) Filter.atBot (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot (by norm_num : (0:ℝ) < 2) Filter.tendsto_id)

lemma e2 : Filter.Tendsto (fun t : ℝ => Real.exp (-2*t)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0) Filter.tendsto_id)

lemma back {d : ℕ} (l : Filter ℝ) [l.NeBot] (a b : ℝ → ℝ) (x : Fin d → ℝ)
    (hb : Filter.Tendsto b l (nhds 0)) (hab : ∀ t, b t * a t = 1)
    (h : Filter.Tendsto (fun t => a t • x) l (nhds 0)) : x = 0 := by
  have h2 := hb.smul h
  simp only [smul_smul, hab, one_smul, smul_zero] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2

end OMA_H_S

open OMA.S_mo_441024 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_441024.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k m c
    refine ⟨?_, ?_, ?_⟩
    · intro p
      simp [morseFlow]
    · intro s t p
      simp only [morseFlow, smul_smul, ← Real.exp_add, mul_add]
    · intro t p ht hp
      rw [val]
      unfold morseFunc
      have h1 : 1 < Real.exp (4*t) := Real.one_lt_exp_iff.2 (by linarith)
      have h2 : Real.exp (-(4*t)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have a := sq_nn p.1
      have b := sq_nn p.2
      rcases a.lt_or_eq with a' | a'
      · nlinarith
      rcases b.lt_or_eq with b' | b'
      · nlinarith
      exact absurd (Prod.ext (sq_zero _ a'.symm) (sq_zero _ b'.symm)) hp
  · intro k m p
    constructor
    · constructor
      · intro h
        have h2 := (continuous_snd.tendsto _).comp h
        exact back Filter.atBot (fun t => Real.exp (-2*t)) (fun t => Real.exp (2*t)) p.2 e1
          (fun t => by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero) h2
      · intro h
        have := (e1.smul_const p.1).prodMk_nhds
          (tendsto_const_nhds (x := (0 : Fin m → ℝ)) (f := Filter.atBot (α := ℝ)))
        simpa [morseFlow, h] using this
    · constructor
      · intro h
        have h2 := (continuous_fst.tendsto _).comp h
        exact back Filter.atTop (fun t => Real.exp (2*t)) (fun t => Real.exp (-2*t)) p.1 e2
          (fun t => by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero) h2
      · intro h
        have := (tendsto_const_nhds (x := (0 : Fin k → ℝ)) (f := Filter.atTop (α := ℝ))).prodMk_nhds
          (e2.smul_const p.2)
        simpa [morseFlow, h] using this
  · intro k m c ε a p hε hεa hp
    have hb := sq_nn p.2
    generalize hbd : sqNorm p.2 = b at hb
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (a^2 + 4*ε*b) := ⟨_, rfl⟩
    have hs2 : s^2 = a^2 + 4*ε*b := by
      rw [hs, Real.sq_sqrt]; positivity
    have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
    have hsa : a ≤ s := by nlinarith [mul_nonneg hε.le hb]
    obtain ⟨u, hu⟩ : ∃ u, u = (a + s)/(2*ε) := ⟨_, rfl⟩
    have hu1 : 1 < u := by
      rw [hu, lt_div_iff₀ (by linarith)]; linarith
    have hu0 : 0 < u := by linarith
    have hq : ε * u^2 - a*u - b = 0 := by
      rw [hu]; field_simp; nlinarith
    have hex : morseFunc c (morseFlow (Real.log u / 4) p) = c - a := by
      rw [val, hp, hbd, show 4 * (Real.log u / 4) = Real.log u by ring, Real.exp_neg, Real.exp_log hu0]
      field_simp
      linear_combination (-1 : ℝ) * hq
    have ht0 : 0 < Real.log u / 4 := by
      have := Real.log_pos hu1; positivity
    refine ⟨Real.log u / 4, ⟨ht0, hex⟩, ?_⟩
    rintro t ⟨_, ht⟩
    have anti : StrictAnti (fun t => morseFunc c (morseFlow t p)) := by
      intro x y hxy
      simp only [val, hp, hbd]
      have h1 : Real.exp (4*x) < Real.exp (4*y) := Real.exp_lt_exp.2 (by linarith)
      have h2 : Real.exp (-(4*y)) ≤ Real.exp (-(4*x)) := Real.exp_le_exp.2 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right h2 hb, mul_lt_mul_of_pos_right h1 hε]
    exact anti.injective (ht.trans hex.symm)
  · intro k m t p
    constructor
    · have : morseFlow (k := k) (m := m) t = morseFlowDeriv k m t := by
        funext q
        simp [morseFlow, morseFlowDeriv]
      rw [this]
      exact (morseFlowDeriv k m t).hasFDerivAt
    · rw [Matrix.det_smul, Matrix.det_one, mul_one]
      positivity
  · intro C _ _ K f _ hf
    have excl : ∀ α β γ : C, ¬ (IsVStep K f α β ∧ IsVStep K f γ α) := by
      rintro α β γ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      obtain ⟨α', hne, h5, h6⟩ := K.diamond γ α β h3 h1
      have x : f α' < f β := by
        by_contra h
        exact hne (hf.2 β α' α h6 (not_lt.1 h) h1 h2)
      have y : f γ < f α' := by
        by_contra h
        exact hne (hf.1 γ α' α h5 (not_lt.1 h) h3 h4)
      linarith
    have step : ∀ a b, IsVPathStep K f a b → f b < f a := by
      rintro a b ⟨β, ⟨h1, h2⟩, h3, h4⟩
      have : f b < f β := by
        by_contra h
        exact h4 (hf.2 β b a h3 (not_lt.1 h) h1 h2)
      linarith
    have desc : ∀ α γ : C, Relation.TransGen (IsVPathStep K f) α γ → f γ < f α := by
      intro a b h
      induction h with
      | single h => exact step _ _ h
      | tail _ h ih => exact (step _ _ h).trans ih
    refine ⟨excl, desc, fun a h => lt_irrefl _ (desc a a h), ?_⟩
    classical
    have key : ∑ α ∈ Finset.univ.filter (fun x => ¬ IsCritical K f x), (-1 : ℤ) ^ K.dim α = 0 := by
      have partner : ∀ a, ¬ IsCritical K f a → ∃ b, IsVStep K f a b ∨ IsVStep K f b a := by
        intro a ha
        by_contra h
        push Not at h
        apply ha
        constructor
        · intro b hb
          by_contra h'
          exact (h b).1 ⟨hb, not_lt.1 h'⟩
        · intro b hb
          by_contra h'
          exact (h b).2 ⟨hb, not_lt.1 h'⟩
      have nc : ∀ a b, IsVStep K f a b → ¬ IsCritical K f a ∧ ¬ IsCritical K f b := by
        intro a b h
        exact ⟨fun c => not_lt.2 h.2 (c.1 b h.1), fun c => not_lt.2 h.2 (c.2 a h.1)⟩
      have uniq : ∀ a b b', (IsVStep K f a b ∨ IsVStep K f b a) →
          (IsVStep K f a b' ∨ IsVStep K f b' a) → b = b' := by
        intro a b b' h h'
        rcases h with h | h <;> rcases h' with h' | h'
        · exact hf.1 a b b' h.1 h.2 h'.1 h'.2
        · exact absurd ⟨h, h'⟩ (excl a b b')
        · exact absurd ⟨h', h⟩ (excl a b' b)
        · exact hf.2 a b b' h.1 h.2 h'.1 h'.2
      refine Finset.sum_involution
        (fun a ha => Classical.choose (partner a (Finset.mem_filter.1 ha).2)) ?_ ?_ ?_ ?_
      · intro a ha
        have s := Classical.choose_spec (partner a (Finset.mem_filter.1 ha).2)
        rcases s with s | s
        · rw [K.face_dim _ _ s.1, pow_succ]; ring
        · conv_lhs => arg 1; rw [K.face_dim _ _ s.1, pow_succ]
          ring
      · intro a ha _ heq
        have s := Classical.choose_spec (partner a (Finset.mem_filter.1 ha).2)
        rw [heq] at s
        have := K.face_dim a a (s.elim (·.1) (·.1))
        omega
      · intro a ha
        have s := Classical.choose_spec (partner a (Finset.mem_filter.1 ha).2)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases s with s | s
        · exact (nc _ _ s).2
        · exact (nc _ _ s).1
      · intro a ha
        have s := Classical.choose_spec (partner a (Finset.mem_filter.1 ha).2)
        have hn : ¬ IsCritical K f (Classical.choose (partner a (Finset.mem_filter.1 ha).2)) := by
          rcases s with s | s
          · exact (nc _ _ s).2
          · exact (nc _ _ s).1
        exact uniq _ _ _ (Classical.choose_spec (partner _ hn)) s.symm
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => IsCritical K f x)
      (fun α => (-1 : ℤ) ^ K.dim α)
    rw [key, add_zero] at this
    convert this
