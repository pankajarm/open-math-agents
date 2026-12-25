import OMAStatements.S_mo_366911
import Mathlib

namespace OMA_H_S
open TopologicalSpace

lemma one (X : Type) [TopologicalSpace X] :
    (∀ U : Opens X, U ⊔ Uᶜ = ⊤) ↔ ∀ U : Set X, IsOpen U → IsClosed U := by
  constructor
  · intro h U hU
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    have h1 := h ⟨U, hU⟩
    have hx' : x ∈ (⟨U, hU⟩ ⊔ (⟨U, hU⟩ : Opens X)ᶜ : Opens X) := by rw [h1]; trivial
    rcases hx' with h2 | h2
    · exact absurd h2 hx
    · refine ⟨((⟨U, hU⟩ : Opens X)ᶜ : Opens X), ?_, Opens.isOpen _, h2⟩
      intro y hy hyU
      have : (⟨U, hU⟩ : Opens X) ⊓ (⟨U, hU⟩ : Opens X)ᶜ = ⊥ := inf_compl_self _
      have hm : y ∈ ((⟨U, hU⟩ : Opens X) ⊓ (⟨U, hU⟩ : Opens X)ᶜ : Opens X) := ⟨hyU, hy⟩
      rw [this] at hm
      exact hm
  · intro h U
    have hc : IsOpen (U : Set X)ᶜ := (h U U.isOpen).isOpen_compl
    let V : Opens X := ⟨_, hc⟩
    have hV : V ≤ Uᶜ := by
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      ext x
      simp [V]
    rw [eq_top_iff]
    intro x _
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · exact Or.inr (hV hx)

lemma card_Q (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [Fintype Q]
    (h : Nat.Coprime p (Fintype.card Q)) (f : Q →* Multiplicative (ZMod p)) : f = 1 := by
  ext q
  have h1 : orderOf (f q) ∣ Fintype.card Q := (orderOf_map_dvd f q).trans orderOf_dvd_card
  have h2 : orderOf (f q) ∣ p := by
    have := orderOf_dvd_card (x := f q)
    simpa using this
  have : orderOf (f q) = 1 := Nat.eq_one_of_dvd_coprimes h h2 h1
  simpa using orderOf_eq_one_iff.mp this

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_366911.main := by
  refine ⟨fun X _ => OMA_H_S.one X, ?_, ?_⟩
  · intro G _
    classical
    refine ⟨{ toFun := fun S => decide (PUnit.unit ∈ S.1)
              invFun := fun b => ⟨{_x | b = true}, fun _ _ h => h⟩
              left_inv := ?_
              right_inv := ?_
              map_rel_iff' := ?_ }, ?_⟩
    · intro S
      apply Subtype.ext
      ext x
      simp
    · intro b
      cases b <;> simp
    · intro a b
      change decide (PUnit.unit ∈ a.1) ≤ decide (PUnit.unit ∈ b.1) ↔ a.1 ⊆ b.1
      rw [Bool.le_iff_imp]
      simp only [decide_eq_true_eq]
      constructor
      · intro h x hx
        exact h hx
      · intro h hx
        exact h hx
    · intro S
      simp
  · intro p _ Q _ _ h
    have hp : p.Prime := Fact.out
    have c2 : Nat.card (Q →* Multiplicative (ZMod p)) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => by rw [OMA_H_S.card_Q p Q h a, OMA_H_S.card_Q p Q h b]⟩, ⟨1⟩⟩
    have c1 : Nat.card (Multiplicative (ZMod p) × Q →* Multiplicative (ZMod p)) = p := by
      have e : (Multiplicative (ZMod p) × Q →* Multiplicative (ZMod p)) ≃ ZMod p := by
        refine
          { toFun := fun f => Multiplicative.toAdd (f (Multiplicative.ofAdd 1, 1))
            invFun := fun a => (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft a)).comp (MonoidHom.fst _ _)
            left_inv := ?_
            right_inv := ?_ }
        · intro f
          apply MonoidHom.ext
          rintro ⟨x, q⟩
          have hq : f (1, q) = 1 := by
            have := OMA_H_S.card_Q p Q h (f.comp (MonoidHom.inr _ _))
            exact DFunLike.congr_fun this q
          have hx : x = (Multiplicative.ofAdd (1 : ZMod p)) ^ (Multiplicative.toAdd x).val := by
            apply Multiplicative.toAdd.injective
            simp
          have hxq : (x, q) = (Multiplicative.ofAdd (1 : ZMod p), (1 : Q)) ^ (Multiplicative.toAdd x).val * (1, q) := by
            ext
            · simpa using hx
            · simp
          conv_rhs => rw [hxq, map_mul, map_pow, hq, mul_one]
          apply Multiplicative.toAdd.injective
          simp [mul_comm]
        · intro a
          simp
      rw [Nat.card_congr e, Nat.card_zmod]
    refine ⟨c1, c2, ?_⟩
    rw [c1, c2]
    exact hp.one_lt.ne'
