import OMAStatements.S_oeis_a338998_c2
import Mathlib.Init

open OMA.S_oeis_a338998_c2

private theorem hasPrime (m : Nat) (hm : 2 ≤ m) : ∃ p, prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : prime m
    · exact ⟨m,hp,Nat.dvd_refl _⟩
    have h : ¬ ∀ d, d ∣ m → d = 1 ∨ d = m := fun e => hp ⟨hm,e⟩
    obtain ⟨d,hd⟩ := Classical.not_forall.mp h
    have hdm : d ∣ m := Classical.byContradiction (fun f => hd (fun h => False.elim (f h)))
    have hne : ¬ (d = 1 ∨ d = m) := fun h => hd (fun _ => h)
    have h₁ := Nat.le_of_dvd (show 0 < m by omega) hdm
    have h₂ := Nat.pos_of_dvd_of_pos hdm (show 0 < m by omega)
    obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
    exact ⟨p,hp,Nat.dvd_trans hpd hdm⟩

private theorem reduceDvd (k p : Nat) (hk : 2 < k) :
    phi k ∣ p*(k-1) ↔ denom k ∣ p := by
  let g := Nat.gcd (phi k) (k-1)
  let b := (k-1) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hc : Nat.Coprime (denom k) b := Nat.coprime_div_gcd_div_gcd hg
  have h₁ : denom k * g = phi k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h₂ : b * g = k-1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h : denom k * g ∣ p*b*g ↔ denom k ∣ p*b := Nat.mul_dvd_mul_iff_right hg
  rw [h₁,Nat.mul_assoc p b g,h₂] at h
  exact h.trans ⟨hc.dvd_of_dvd_mul_right, fun hp => Nat.dvd_mul_right_of_dvd hp _⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a338998_c2.main := by
  intro k hk _
  have key (p) (hp : witness k p) : denom k = 1 ∨ denom k = p :=
    hp.1.2 _ ((reduceDvd k p hk).mp hp.2.2)
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · rintro ⟨p,hp⟩
    rcases key p hp with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; exact ⟨hp.1,hp.2.1⟩)
  · rintro (h | ⟨hp,hd⟩)
    · obtain ⟨p,hp,hd⟩ := hasPrime (k-1) (by omega)
      exact ⟨p,hp,hd,(reduceDvd k p hk).mpr (by rw [h]; exact Nat.one_dvd _)⟩
    · exact ⟨denom k,hp,hd,(reduceDvd k _ hk).mpr (Nat.dvd_refl _)⟩
  · intro p hp h
    exact ((key p hp).resolve_left h).symm
  · have h := reduceDvd k 1 hk
    rw [Nat.one_mul,Nat.dvd_one] at h
    exact h.symm
