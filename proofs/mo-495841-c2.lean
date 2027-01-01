import OMAStatements.S_mo_495841_c2
import Mathlib

open Finset OMA.S_mo_495841_c2

namespace KBChern

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ} {ξ : B}

lemma hart_iff (c : Fin (r + 1) → A) :
    Hartshorne ξ c ↔ Grothendieck ξ (fun i => (-1) ^ (i : ℕ) * c i) := by
  simp [Hartshorne, Grothendieck]

/-- The solution read off from the coordinates of `ξ ^ r`. -/
noncomputable def sol (b : Module.Basis (Fin r) A B) (ξ : B) : Fin (r + 1) → A :=
  Fin.cons 1 fun i => -(b.repr (ξ ^ r)) i.rev

lemma groth_iff (b : Module.Basis (Fin r) A B) (hb : ∀ i, b i = ξ ^ (i : ℕ)) (c : Fin (r + 1) → A)
    (h0 : c 0 = 1) : Grothendieck ξ c ↔ c = sol b ξ := by
  have e : ∑ i : Fin (r + 1), algebraMap A B (c i) * ξ ^ (r - i) =
      ξ ^ r + ∑ j : Fin r, c (j.rev).succ • b j := by
    rw [Fin.sum_univ_succ, h0, ← Equiv.sum_comp Fin.revPerm (fun j : Fin r => c (j.rev).succ • b j)]
    congr 1
    · simp
    · refine sum_congr rfl fun i _ => ?_
      rw [Fin.revPerm_apply, Fin.rev_rev, hb, Algebra.smul_def, Fin.val_rev, Fin.val_succ]
  unfold Grothendieck
  rw [e]
  constructor
  · intro h
    have h' : ∑ j : Fin r, c (j.rev).succ • b j = -ξ ^ r := by linear_combination h
    have hr := congrArg b.repr h'
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [h0]; rfl
    · have := DFunLike.congr_fun hr i.rev
      rw [b.repr_sum_self] at this
      simpa [sol] using this
  · intro h
    have : ∑ j : Fin r, c (j.rev).succ • b j = -∑ j, b.repr (ξ ^ r) j • b j := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [h]; simp [sol]
    rw [this, b.sum_repr, add_neg_cancel]

/-- Vieta, in the shape of Grothendieck's relation. -/
lemma vieta (a : Fin r → A) :
    ∑ i : Fin (r + 1), algebraMap A B (esymm a i) * ξ ^ (r - i) =
      ∏ j, (ξ + algebraMap A B (a j)) := by
  have h := Multiset.prod_X_add_C_eq_sum_esymm ((univ : Finset (Fin r)).val.map a)
  have h2 := congrArg (Polynomial.eval₂ (algebraMap A B) ξ) h
  rw [Multiset.card_map, card_val, card_univ, Fintype.card_fin] at h2
  simp only [Multiset.map_map, Function.comp_def, Polynomial.eval₂_finset_sum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Finset.esymm_map_val] at h2
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap A B (esymm a i) * ξ ^ (r - i)) (r + 1)]
  refine h2.symm.trans ?_
  change Polynomial.eval₂ _ _ (∏ j, (Polynomial.X + Polynomial.C (a j))) = _
  rw [Polynomial.eval₂_finset_prod]
  simp

lemma esymm_zero (a : Fin r → A) : esymm a 0 = 1 := by simp [esymm]

lemma esymm_neg (a : Fin r → A) (i : ℕ) : esymm (fun j => -a j) i = (-1) ^ i * esymm a i := by
  unfold esymm
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [prod_neg, (mem_powersetCard.mp hs).2]

lemma sgn (i : ℕ) (x : A) : (-1) ^ i * ((-1) ^ i * x) = x := by
  rw [← mul_assoc, ← mul_pow]; simp

end KBChern
open KBChern

theorem OMA.solution : type_of% @OMA.S_mo_495841_c2.main := by
  intro A B _ _ _ r ξ b hb
  have G := groth_iff b hb
  have s0 : sol b ξ 0 = 1 := rfl
  refine ⟨?_, ?_, hart_iff, ?_⟩
  · refine ⟨fun i => (-1) ^ (i : ℕ) * sol b ξ i, ⟨by simp [s0], ?_⟩, ?_⟩
    · rw [hart_iff]
      simp only [sgn]
      exact (G _ s0).mpr rfl
    · rintro c ⟨h0, hc⟩
      rw [hart_iff, G _ (by simp [h0])] at hc
      funext i
      rw [← hc, sgn]
  · exact ⟨sol b ξ, ⟨s0, (G _ s0).mpr rfl⟩, fun c hc => (G c hc.1).mp hc.2⟩
  · intro a ha c h0
    have hs : (fun i : Fin (r + 1) => esymm (fun j => -a j) i) = sol b ξ := by
      refine (G _ (esymm_zero _)).mp ?_
      unfold Grothendieck
      rw [vieta]
      simpa [sub_eq_add_neg] using ha
    constructor
    · rw [hart_iff, G _ (by simp [h0]), ← hs]
      constructor
      · intro h i
        have := congrFun h i
        simp only [esymm_neg] at this
        rw [← sgn i (c i), this, sgn]
      · intro h
        funext i
        simp only [esymm_neg, h i]
    · rw [G c h0, ← hs]
      exact ⟨fun h i => congrFun h i, fun h => funext h⟩
