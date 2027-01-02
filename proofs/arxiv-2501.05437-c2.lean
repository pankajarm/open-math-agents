import OMAStatements.S_arxiv_2501_05437_c2
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2501_05437_c2

private theorem zero_of_crosses (f : ℝ → ℝ) (a b : ℝ)
    (hab : a < b) (h : crosses f a b) :
    ∃ s, a < s ∧ s < b ∧ f s = 0 := by
  obtain ⟨ha, hb, hc⟩ := h
  let S := { t : ℝ | a ≤ t ∧ t ≤ b ∧ f t ≤ 0 }
  have ini : a ∈ S := ⟨le_rfl, hab.le, ha.le⟩
  have ne : S.Nonempty := ⟨a, ini⟩
  have ub : ∀ t ∈ S, t ≤ b := fun _ ht => ht.2.1
  have bound : BddAbove S := ⟨b, fun _ ht => ht.2.1⟩
  let s := sSup S
  have hs : a ≤ s := le_csSup bound ini
  have he : s ≤ b := csSup_le ne ub
  have notpos : f s ≤ 0 := by
    by_contra! hp
    obtain ⟨d, hd, hd'⟩ := hc s hs he (f s) hp
    have hle : s ≤ s - d := by
      apply csSup_le ne
      intro t ht
      have ht' : t ≤ s := le_csSup bound ht
      by_contra! hlt
      have hft := (abs_lt.mp (hd' t ht.1 ht.2.1
        (abs_lt.mpr ⟨by linarith, by linarith⟩))).1
      linarith [ht.2.2]
    linarith
  have hs' : s < b := he.lt_of_ne (by intro e; rw [e] at notpos; exact hb.not_ge notpos)
  have notneg : 0 ≤ f s := by
    by_contra! hn
    obtain ⟨d, hd, hd'⟩ := hc s hs he (-f s) (by linarith)
    let t := min b (s + d/2)
    have hst : s < t := lt_min hs' (by linarith)
    have htb : t ≤ b := min_le_left _ _
    have htd : t ≤ s + d/2 := min_le_right _ _
    have hft := (abs_lt.mp (hd' t (hs.trans hst.le) htb
      (abs_lt.mpr ⟨by linarith, by linarith⟩))).2
    have hm : t ∈ S := ⟨hs.trans hst.le, htb, by linarith⟩
    exact hst.not_ge (le_csSup bound hm)
  refine ⟨s, hs.lt_of_ne ?_, hs', le_antisymm notpos notneg⟩
  intro heq
  rw [← heq] at notneg
  exact ha.not_ge notneg

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437_c2.main := by
  intro a b x z hab hcone h
  obtain ⟨t, ht, hu, hz⟩ := zero_of_crosses _ _ _ hab h
  obtain ⟨hx, _, hn⟩ := hcone t ht.le hu.le
  change z t - 2*x t = 0 at hz
  rw [sub_eq_zero.mp hz] at hn
  have fac : (x t)^2 * (12*x t - 6) = 0 := by linarith
  have he := (mul_eq_zero.mp fac).resolve_left (pow_ne_zero _ hx.ne')
  exact ⟨t, ht, hu, by linarith, by linarith⟩
