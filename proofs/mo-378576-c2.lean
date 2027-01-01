import OMAStatements.S_mo_378576_c2
import Mathlib.Analysis.Calculus.ContDiff.Comp

open OMA.S_mo_378576_c2

private lemma pull_inv {f : ℝ → ℝ} (hf : scalar f) : invariant (pull f) :=
  ⟨hf.1.comp contDiff_snd, fun _ n p => hf.2 n p.2⟩

private lemma descend {F : P → ℝ} (h : invariant F) : ∃ f, scalar f ∧ F = pull f := by
  let f : ℝ → ℝ := fun y => F (0,y)
  refine ⟨f, ⟨h.1.comp (contDiff_const.prodMk contDiff_id), ?_⟩, ?_⟩
  · intro n y
    simpa [f] using h.2 0 n (0,y)
  · funext p
    simpa [f,pull] using h.2 p.1 0 (0,p.2)

private lemma dx_pull (f : ℝ → ℝ) : dx (pull f) = fun _ => 0 := by
  funext p
  simp [dx,pull]

private lemma dy_pull (f : ℝ → ℝ) : dy (pull f) = pull (deriv f) := rfl

private lemma criterion (f : ℝ → ℝ) : orbit (pull f) ↔ ordinary f := by
  simp only [orbit, dx_pull, dy_pull]
  simp only [dx, dy, deriv_const, pull, zero_mul, zero_add, true_implies, true_and]
  constructor
  · intro h y hy hzero
    have he := (h (0,y) hy 0 1).mp
    exact one_ne_zero (he (by simpa using hzero))
  · intro h p hp a b
    rw [mul_eq_zero, or_iff_right (h p.2 hp)]

private lemma pureJet (f : ℝ → ℝ) (n : ℕ) :
    coordJet (pull f) (List.replicate n true) = pull (jet f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, coordJet, ih, dy_pull, jet]

private lemma allJets (f : ℝ → ℝ) (w : List Bool) :
    coordJet (pull f) w =
      if false ∈ w then (fun _ => 0) else pull (jet f w.length) := by
  induction w with
  | nil => simp [coordJet,jet]
  | cons b w ih =>
    cases b <;> by_cases hw : false ∈ w <;>
      simp [coordJet, ih, hw, dx_pull, dy_pull, jet] <;> funext p <;> simp [dx, dy]

private lemma compareJets (f g : ℝ → ℝ) (m : ℕ) {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    closePlane (pull f) (pull g) m R ε ↔ closeLine f g m R ε := by
  constructor
  · intro h n hn y hy
    have q := h (List.replicate n true) (by simpa using hn) (0,y)
      (by simpa using hr.le) hy
    rw [pureJet, pureJet] at q
    exact q
  · intro h w hw p _ hp
    rw [allJets, allJets]
    by_cases hz : false ∈ w
    · simpa [hz] using he
    · simpa [hz,pull] using h _ hw p.2 hp

theorem OMA.solution : type_of% @OMA.S_mo_378576_c2.main := by
  refine ⟨criterion, ?_, ?_⟩
  · intro h f hf m R ε hr he
    obtain ⟨G,hG,hm,hc⟩ := h _ (pull_inv hf) m R ε hr he
    obtain ⟨g,hg,rfl⟩ := descend hG
    exact ⟨g,hg,(criterion g).mp hm,(compareJets f g m hr he).mp hc⟩
  · intro h F hF m R ε hr he
    obtain ⟨f,hf,rfl⟩ := descend hF
    obtain ⟨g,hg,hm,hc⟩ := h _ hf m R ε hr he
    exact ⟨pull g,pull_inv hg,(criterion g).mpr hm,(compareJets f g m hr he).mpr hc⟩
