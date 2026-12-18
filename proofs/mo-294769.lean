import OMAStatements.S_mo_294769
import Mathlib.Tactic

theorem W44_total_lin {P : Type} (X Y Z : P → Int) (a b : Int) (l : List P) :
    OMA.S_mo_294769.total (fun q => a * X q + b * Y q + Z q) l =
      a * OMA.S_mo_294769.total X l + b * OMA.S_mo_294769.total Y l +
        OMA.S_mo_294769.total Z l := by
  induction l with
  | nil => simp [OMA.S_mo_294769.total]
  | cons x xs ih =>
    simp only [OMA.S_mo_294769.total, ih]
    ring

theorem W44_total_nonneg {P : Type} (X : P → Int) (hX : ∀ q, 0 ≤ X q) (l : List P) :
    0 ≤ OMA.S_mo_294769.total X l := by
  induction l with
  | nil => simp [OMA.S_mo_294769.total]
  | cons x xs ih =>
    simp only [OMA.S_mo_294769.total]
    linarith [hX x]

theorem W44_total_zero {P : Type} (X : P → Int) (hX : ∀ q, 0 ≤ X q) (l : List P)
    (h : OMA.S_mo_294769.total X l = 0) (p : P) (hp : p ∈ l) : X p = 0 := by
  induction l with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [OMA.S_mo_294769.total] at h
    have h1 := W44_total_nonneg X hX xs
    have h2 := hX x
    rcases List.mem_cons.mp hp with rfl | hp'
    · linarith
    · exact ih (by linarith) hp'

theorem OMA.solution : type_of% @OMA.S_mo_294769.main := by
  intro g S M C f point family closedS closedM hpoint hK hP hlin hsec himg
  refine ⟨fun n => OMA.S_mo_294769.image f (OMA.S_mo_294769.sectionExists C
    (fun s p => ((n:ℤ)+1) * (C s).K p + (-((n:ℤ)+1) * (2*g-2)) * point s p)),
    fun n => himg _ (hsec _ (hlin _ _ hK hP _ _)), ?_⟩
  intro x
  constructor
  · rintro ⟨n, s, hs, F, hF, hpos⟩
    refine ⟨s, hs, n, F, hF, ?_⟩
    intro p
    obtain ⟨l, hpl, hKl, hFl, hptl⟩ := (C s).degrees F hF p
    have hpt : ∀ q, point s q = (C s).pt q := by
      intro q
      by_cases hq : q = (C s).mark
      · subst hq
        rw [(hpoint s).1, (C s).ptMark]
      · rw [(hpoint s).2 q hq, (C s).ptOther q hq]
    have hG : ∀ q, 0 ≤ ((n:ℤ)+1) * (C s).K q + (-((n:ℤ)+1) * (2*g-2)) * (C s).pt q + F q := by
      intro q
      have h := hpos q
      rw [← hpt]
      exact h
    have htot := W44_total_lin (C s).K (C s).pt F ((n:ℤ)+1) (-((n:ℤ)+1) * (2*g-2)) l
    rw [hKl, hFl, hptl] at htot
    have h0 := W44_total_zero
      (fun q => ((n:ℤ)+1) * (C s).K q + (-((n:ℤ)+1) * (2*g-2)) * (C s).pt q + F q)
      hG l (by rw [htot]; ring) p hpl
    rw [hpt]
    linear_combination h0
  · rintro ⟨s, hs, n, F, hF, heq⟩
    refine ⟨n, s, hs, F, hF, fun p => ?_⟩
    have h : ((n:ℤ)+1) * (C s).K p + (-((n:ℤ)+1) * (2*g-2)) * point s p + F p = 0 := by
      linear_combination heq p
    show 0 ≤ ((n:ℤ)+1) * (C s).K p + (-((n:ℤ)+1) * (2*g-2)) * point s p + F p
    rw [h]
