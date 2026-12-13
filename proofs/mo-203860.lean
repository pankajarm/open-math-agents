import OMAStatements.S_mo_203860
import Mathlib.Tactic

namespace W17P203860
open OMA.S_mo_203860

lemma der_zero {R A : Type} [CommRing R] [Ring A] [Module R A] {D : A → A}
    (hD : IsDerivation R D) : D 0 = 0 := by
  have h := hD.1 0 0
  rw [add_zero] at h
  have h2 : D 0 + 0 = D 0 + D 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

lemma der_one {R A : Type} [CommRing R] [Ring A] [Module R A] {D : A → A}
    (hD : IsDerivation R D) : D 1 = 0 := by
  have h := hD.2.2 1 1
  rw [mul_one, mul_one, one_mul] at h
  have h2 : D 1 + 0 = D 1 + D 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

lemma comm_der {R A : Type} [CommRing R] [Ring A] [Module R A] {D₁ D₂ : A → A}
    (h₁ : IsDerivation R D₁) (h₂ : IsDerivation R D₂) :
    IsDerivation R (commBracket D₁ D₂) := by
  refine ⟨fun u v => ?_, fun c u => ?_, fun u v => ?_⟩
  · simp only [commBracket, h₁.1, h₂.1]
    abel
  · simp only [commBracket, h₁.2.1, h₂.2.1]
    rw [smul_sub]
  · simp only [commBracket, h₁.2.2, h₂.2.2, h₁.1, h₂.1]
    noncomm_ring

lemma act_zero {G A : Type} [AddCommGroup A] {actA : G → A → A}
    (hadd : ∀ g : G, ∀ u v : A, actA g (u + v) = actA g u + actA g v) (g : G) :
    actA g 0 = 0 := by
  have h := hadd g 0 0
  rw [add_zero] at h
  have h2 : actA g 0 + 0 = actA g 0 + actA g 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

lemma act_sub {G A : Type} [AddCommGroup A] {actA : G → A → A}
    (hadd : ∀ g : G, ∀ u v : A, actA g (u + v) = actA g u + actA g v) (g : G) (u v : A) :
    actA g (u - v) = actA g u - actA g v := by
  have h := hadd g (u - v) v
  rw [sub_add_cancel] at h
  rw [h]
  abel

end W17P203860

open W17P203860 OMA.S_mo_203860 in
theorem OMA.solution : type_of% @OMA.S_mo_203860.main := by
  intro R A B X G _ _ _ _ _ br prolong σStar actA actB hprol hadd hequiv
  obtain ⟨hpder, hpadd, hpsmul, hpbr⟩ := hprol
  have hp0 : ∀ u : A, prolong 0 u = 0 := by
    intro u
    have h := hpadd 0 0 u
    rw [add_zero] at h
    have h2 : prolong 0 u + 0 = prolong 0 u + prolong 0 u := by rw [add_zero]; exact h
    exact (add_left_cancel h2).symm
  have hpneg : ∀ (x : X) (u : A), prolong (-x) u = - prolong x u := by
    intro x u
    have h := hpadd x (-x) u
    rw [add_neg_cancel, hp0] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro D₁ D₂ h₁ h₂
    exact comm_der h₁ h₂
  · intro D u
    simp [commBracket]
  · intro D₁ D₂ D₃ h₁ h₂ h₃ u
    have e1 : ∀ (D : A → A), IsDerivation R D → ∀ a b : A, D (a - b) = D a - D b := by
      intro D hDd a b
      have h := hDd.1 (a - b) b
      rw [sub_add_cancel] at h
      rw [h]
      abel
    simp only [commBracket, e1 D₁ h₁, e1 D₂ h₂, e1 D₃ h₃]
    abel
  · intro D hD
    refine ⟨der_zero hD, der_one hD, ?_, ?_⟩
    · intro u v hu hv
      exact ⟨by rw [hD.1, hu, hv, add_zero], by rw [hD.2.2, hu, hv, mul_zero, zero_mul, add_zero]⟩
    · intro c u hu
      rw [hD.2.1, hu, smul_zero]
  · intro f
    exact hp0 (σStar f)
  · intro x y hx hy f
    rw [hpadd, hx f, hy f, add_zero]
  · intro c x hx f
    rw [hpsmul, hx f, smul_zero]
  · intro x hx f
    rw [hpneg, hx f, neg_zero]
  · intro x y hx hy f
    rw [hpbr]
    show prolong x (prolong y (σStar f)) - prolong y (prolong x (σStar f)) = 0
    rw [hx f, hy f, der_zero (hpder x), der_zero (hpder y), sub_zero]
  · intro D₁ D₂ hg₁ hg₂ g u
    show D₁ (D₂ (actA g u)) - D₂ (D₁ (actA g u)) = actA g (D₁ (D₂ u) - D₂ (D₁ u))
    rw [hg₂ g u, hg₁ g (D₂ u), hg₁ g u, hg₂ g (D₁ u), act_sub hadd]
  · intro D hg f hf g
    rw [hequiv, hg g (σStar f), hf, act_zero hadd]
