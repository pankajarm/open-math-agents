import OMAStatements.S_mo_345156_c2
import Mathlib.Data.Real.Basic

open OMA.S_mo_345156_c2

theorem OMA.solution : type_of% @OMA.S_mo_345156_c2.main := by
  rintro n f p H ⟨r, hr, strict⟩ ⟨v, hv, hz⟩ tangent
  obtain ⟨γ, _, ⟨a, ha, level⟩, cont, vel⟩ := tangent v hz
  obtain ⟨b, hb, near⟩ := cont r hr
  apply hv
  funext i
  change v i = 0
  apply Classical.byContradiction
  intro hi
  obtain ⟨c, hc, est⟩ := vel i |v i| (abs_pos.mpr hi)
  let d := min a (min b c)
  have hd : 0 < d := lt_min ha (lt_min hb hc)
  let t := d / 2
  have ht : 0 < t := half_pos hd
  have htd : t < d := half_lt_self hd
  obtain ⟨hta, htbc⟩ := lt_min_iff.mp htd
  obtain ⟨htb, htc⟩ := lt_min_iff.mp htbc
  have fixed : γ t = p := by
    apply Classical.byContradiction
    intro h
    exact (strict _ (near t ht htb) h).ne (level t ht hta).symm
  have he := est t ht htc
  rw [fixed, sub_self, zero_div, zero_sub, abs_neg] at he
  exact lt_irrefl _ he
