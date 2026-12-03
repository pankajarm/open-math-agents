import OMAStatements.S_mo_176179
import Mathlib

namespace OMA.W250_176179

def homProdEquiv (K G H : Type) [Group K] [Group G] [Group H] :
    (K →* G × H) ≃ (K →* G) × (K →* H) where
  toFun g := ((MonoidHom.fst G H).comp g, (MonoidHom.snd G H).comp g)
  invFun q := q.1.prod q.2
  left_inv g := by ext <;> simp
  right_inv q := by ext <;> simp

theorem rep_mul (f : OMA.S_mo_176179.FinGrpFun) (hf : OMA.S_mo_176179.IsRepresentable f)
    (G H : Type) [Group G] [Finite G] [Group H] [Finite H] :
    f (G × H) = f G * f H := by
  obtain ⟨K, _, hK⟩ := hf
  obtain ⟨_, h1⟩ := hK (G × H)
  obtain ⟨_, h2⟩ := hK G
  obtain ⟨_, h3⟩ := hK H
  rw [h1, h2, h3, Nat.card_congr (homProdEquiv K G H), Nat.card_prod]

theorem rep_pos (f : OMA.S_mo_176179.FinGrpFun) (hf : OMA.S_mo_176179.IsRepresentable f)
    (G : Type) [Group G] [Finite G] : 0 < f G := by
  obtain ⟨K, _, hK⟩ := hf
  obtain ⟨_, h1⟩ := hK G
  rw [h1]
  have : Nonempty (K →* G) := ⟨1⟩
  exact Nat.card_pos

theorem rep_ppow (f : OMA.S_mo_176179.FinGrpFun) (hf : OMA.S_mo_176179.IsRepresentable f)
    (p k : ℕ) [hp : Fact p.Prime] :
    ∃ l : ℕ, f (Multiplicative (ZMod (p ^ k))) = p ^ l := by
  obtain ⟨K, _, hK⟩ := hf
  obtain ⟨_, h1⟩ := hK (Multiplicative (ZMod (p ^ k)))
  rw [h1]
  have hpg : IsPGroup p (K →* Multiplicative (ZMod (p ^ k))) := by
    intro g
    refine ⟨k, ?_⟩
    ext x
    have hne : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have : (g x) ^ (p ^ k) = 1 := by
      have hc : Nat.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by
        simp [Nat.card_eq_fintype_card, ZMod.card]
      have := pow_card_eq_one' (G := Multiplicative (ZMod (p ^ k))) (x := g x)
      rwa [hc] at this
    simp [this]
  exact IsPGroup.iff_card.mp hpg

end OMA.W250_176179

theorem OMA.solution : type_of% @OMA.S_mo_176179.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf p k _ _
    obtain ⟨f₁, f₂, h₁, h₂, h⟩ := hf
    obtain ⟨a, ha⟩ := OMA.W250_176179.rep_ppow f₁ h₁ p k
    have hd : f (Multiplicative (ZMod (p ^ k))) ∣ p ^ a := by
      rw [← ha, ← h]
      exact Dvd.intro _ rfl
    obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
    exact ⟨l, hl⟩
  · intro f hf G H _ _ _ _ i hi
    obtain ⟨K, _, hK⟩ := hf
    obtain ⟨_, hG⟩ := hK G
    obtain ⟨_, hH⟩ := hK H
    rw [hG, hH]
    have hinj : Function.Injective (fun g : K →* G => i.comp g) := by
      intro g₁ g₂ hg
      ext x
      exact hi (DFunLike.congr_fun hg x)
    exact Nat.card_le_card_of_injective _ hinj
  · intro f hf G H _ _ _ _
    obtain ⟨f₁, f₂, h₁, h₂, h⟩ := hf
    have e1 := OMA.W250_176179.rep_mul f₁ h₁ G H
    have e2 := OMA.W250_176179.rep_mul f₂ h₂ G H
    have pos := OMA.W250_176179.rep_pos f₂ h₂ (G × H)
    have hGH := h (G × H)
    rw [e1, e2, ← h G, ← h H] at *
    have : f (G × H) * (f₂ G * f₂ H) = (f G * f H) * (f₂ G * f₂ H) := by
      rw [hGH]; ring
    exact Nat.eq_of_mul_eq_mul_right (by rw [← e2]; exact pos) this
