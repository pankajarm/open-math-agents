import OMAStatements.S_mo_374886_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_374886_c2

private theorem minCuts {L : Type} (D : Data L) (p q : ℤ) (h : family p q) :
    ∃ a b, D.cuts p q a b ∧ a+b = 2*|q| ∧
      ∀ c d, D.cuts p q c d → a+b ≤ c+d := by
  obtain ⟨a,b,hab,hs⟩ := D.efficient p q h
  obtain ⟨ha,hb,he⟩ := D.count p q a b hab
  have ht : a+b = 2*|q| := by
    rcases le_total 0 q with hq | hq
    · rw [abs_of_nonneg hq]; omega
    · rw [abs_of_nonpos hq]; omega
  refine ⟨a,b,hab,ht,?_⟩
  intro c d hcd
  obtain ⟨hc,hd,he'⟩ := D.count p q c d hcd
  omega

private theorem divReal {L : Type} (D : Data L) (p q : ℤ) (h : family p q)
    (hq : q ≠ 0) : ∃ x, D.rep p q x ∧ D.tb x - surface p q = -|q| := by
  obtain ⟨a,b,hab,he,hm⟩ := minCuts D p q h
  have hp := abs_pos.mpr hq
  obtain ⟨x,hx,hval⟩ := D.realize p q a b h hab (by omega) hm
  exact ⟨x,hx,by omega⟩

private theorem down {L : Type} (D : Data L) (p q : ℤ) (x : L) (hx : D.rep p q x)
    (n : ℕ) : ∃ y, D.rep p q y ∧ D.tb y = D.tb x - n := by
  induction n with
  | zero => exact ⟨x, hx, by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨z,hz,hv⟩ := D.stab p q y hy
    exact ⟨z,hz,by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_374886_c2.main := by
  intro L D p q h
  have alt : p = 1 ∨ 0 < q := h.imp_right fun t => lt_trans t.1 t.2.1
  have top : ∃ x, D.rep p q x ∧ D.tb x - surface p q = ceiling p q := by
    by_cases hp : p = 1
    · subst p
      obtain ⟨x,hx,he⟩ := divReal D 1 1 (.inl rfl) (by decide)
      refine ⟨x, (D.core q x).mpr ((D.core 1 x).mp hx), ?_⟩
      simp [surface, ceiling] at he ⊢
      omega
    · rw [show ceiling p q = -|q| from if_neg hp]
      exact divReal D p q h (ne_of_gt (alt.resolve_left hp))
  refine ⟨minCuts D p q h, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨x,hx,rfl⟩
      have ht := D.tight p q x h hx
      have he : (p-1)*(q-p-1) - 1 = surface p q - q := by unfold surface; ring
      rw [he] at ht
      have hc : ceiling p q = -q := by
        unfold ceiling
        split
        · rfl
        · rename_i hp
          rw [abs_of_pos (alt.resolve_left hp)]
      omega
    · intro ht
      obtain ⟨x,hx,he⟩ := top
      obtain ⟨y,hy,hv⟩ := down D p q x hx (ceiling p q - t).toNat
      exact ⟨y,hy,by omega⟩
  · intro hq
    refine ⟨divReal D p q h hq, ?_, ?_⟩
    · rcases le_total 0 q with hn | hn
      · simp [ceiling, abs_of_nonneg hn, hn]
      · have hp : p = 1 := by omega
        rw [show ceiling p q = -q from if_pos hp, abs_of_nonpos hn]
        omega
    · intro hn
      have hp : p = 1 := by omega
      refine ⟨hp, ?_⟩
      rw [show ceiling p q = -q from if_pos hp, abs_of_neg hn]
      omega
