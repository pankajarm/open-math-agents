import OMAStatements.S_mo_200172_c2
import Mathlib

open OMA.S_mo_200172_c2

namespace W6Klein

lemma exists_t (c : ℂ) : ∃ t : ℂ, t ^ 4 + c * t ^ 2 + 1 = 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - 4 * 1 * 1) (by norm_num : 0 < 2)
  have hd : discrim 1 c 1 = r * r := by rw [discrim, ← hr]; ring
  obtain ⟨w, hw⟩ : ∃ w : ℂ, 1 * (w * w) + c * w + 1 = 0 :=
    ⟨_, (quadratic_eq_zero_iff one_ne_zero hd _).2 (Or.inl rfl)⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)
  exact ⟨t, by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht]; linear_combination hw⟩

end W6Klein

theorem OMA.solution : type_of% @OMA.S_mo_200172_c2.main := by
  refine ⟨fun p hp => ?_, fun s hs R hR => ?_⟩
  · obtain ⟨p1, p2, p3⟩ := p
    simp only [quarter, Prod.mk.injEq] at hp ⊢
    obtain ⟨e1, e2, -⟩ := hp
    have : p1 = 0 := by linarith
    have : p2 = 0 := by linarith
    subst_vars; simp
  · rintro ⟨φ, hscale, hequi, hinj⟩
    obtain ⟨t, ht⟩ := W6Klein.exists_t (a s)
    have hv : OnQ s 1 t 0 := ⟨by simp, by simp only [F]; linear_combination ht⟩
    have hσv : OnQ s t (-1) 0 := ⟨by simp, by simp only [F]; linear_combination ht⟩
    have h1 := hequi 1 t 0 hv
    have h2 := hequi t (-1) 0 hσv
    have h3 := hscale 1 t 0 (-1) hv (by norm_num)
    simp only [mul_one, neg_mul, one_mul, mul_zero] at h3
    rw [h3, h1] at h2
    have hfix := hR _ h2.symm
    rw [← h1] at hfix
    obtain ⟨l, hl1, hl2, -⟩ := hinj 1 t 0 t (-1) 0 hv hσv hfix.symm
    rw [mul_one] at hl1
    have ht2 : t ^ 2 = -1 := by linear_combination -hl2 + t * hl1
    have ha : a s = 2 := by
      have : t ^ 4 = 1 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]; norm_num
      rw [this, ht2] at ht; linear_combination -ht
    have : s = 7 / 3 := by simp only [a] at ha; linear_combination 2 / 3 * ha
    rw [this] at hs; norm_num at hs
