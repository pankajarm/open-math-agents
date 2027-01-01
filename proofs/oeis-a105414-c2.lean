import OMAStatements.S_oeis_a105414_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a105414_c2

private theorem oddP (p : Nat) (hp : Nat.Prime p) (h : 2 < p) : p%2 = 1 := by
  by_cases hd : 2 ∣ p
  · have := hp.eq_one_or_self_of_dvd 2 hd
    omega
  · omega

theorem OMA.solution : type_of% @OMA.S_oeis_a105414_c2.main := by
  refine ⟨?_,by decide +kernel⟩
  intro P hb
  have h₀ : next (P 0) (P 1) := hb 0 (by decide)
  have h₆ : next (P 6) (P 7) := hb 6 (by decide)
  obtain ⟨hp,hq,hl,hgap⟩ := h₀
  obtain ⟨hu,hv,hm,hend⟩ := h₆
  have gaps : (Nat.Prime (P 0+2) ∧ Nat.Prime (P 7-2)) ↔
      (P 1 = P 0+2 ∧ P 7 = P 6+2) := by
    constructor
    · rintro ⟨h₁,h₂⟩
      have hp₀ := hp.two_le
      have hp₁ : P 0 ≠ 2 := by
        intro he
        rw [he] at h₁
        exact (by decide : ¬Nat.Prime (2+2)) h₁
      have hprev : P 5 < P 6 := (hb 5 (by decide)).2.2.1
      have h₅ := (hb 5 (by decide)).1.two_le
      have ho := oddP _ hp (by omega)
      have ho' := oddP _ hq (by omega)
      have hu' := oddP _ hu (by omega)
      have hv' := oddP _ hv (by omega)
      constructor
      · by_cases he : P 1 = P 0 + 2
        · exact he
        · exact False.elim (hgap (P 0+2) (by omega) (by omega) h₁)
      · by_cases he : P 7 = P 6 + 2
        · exact he
        · exact False.elim (hend (P 7-2) (by omega) (by omega) h₂)
    · rintro ⟨he,hf⟩
      rw [← he,hf,Nat.add_sub_cancel]
      exact ⟨hq,hu⟩
  refine ⟨gaps,?_⟩
  constructor
  · intro hg
    have he := (gaps.mp hg).1
    have hs : P 1-2 = P 0 := by omega
    exact ⟨hs,by rw [hs]; exact hp,hg.2⟩
  · rintro ⟨he,_,hp7⟩
    have h₀ := hp.two_le
    have hs : P 0+2 = P 1 := by omega
    exact ⟨by rw [hs]; exact hq,hp7⟩
