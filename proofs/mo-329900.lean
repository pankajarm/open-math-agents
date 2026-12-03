import OMAStatements.S_mo_329900
import Mathlib

namespace OMA.P329900

variable {K : Type*} [Field K] {n : ℕ}

abbrev R (K : Type*) [Field K] (n : ℕ) := TrivSqZeroExt K (Fin n → K)

def J (W : Submodule K (Fin n → K)) : Ideal (R K n) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ W}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨by simp [ha1, hb1], by simpa using W.add_mem ha2 hb2⟩
  zero_mem' := ⟨rfl, W.zero_mem⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨by simp [hx1], ?_⟩
    simp only [smul_eq_mul, TrivSqZeroExt.snd_mul, hx1]
    simpa using W.smul_mem c.fst hx2

theorem mem_J (W : Submodule K (Fin n → K)) (x : R K n) :
    x ∈ J W ↔ x.fst = 0 ∧ x.snd ∈ W := Iff.rfl

open Classical in
noncomputable def f (W : Submodule K (Fin n → K)) : Ideal (R K n) :=
  if W = ⊥ then ⊤ else J W

theorem one_notMem_J (W : Submodule K (Fin n → K)) : (1 : R K n) ∉ J W := by
  rw [mem_J]; simp

theorem J_inj (W1 W2 : Submodule K (Fin n → K)) (h : J W1 = J W2) : W1 = W2 := by
  ext w
  have := congrArg (fun I => TrivSqZeroExt.inr w ∈ I) h
  simp only [mem_J, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, true_and] at this
  exact Iff.of_eq this

theorem J_ne_bot (W : Submodule K (Fin n → K)) (hW : W ≠ ⊥) : J W ≠ ⊥ := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  intro h
  have : (TrivSqZeroExt.inr w : R K n) ∈ J W := ⟨rfl, hw⟩
  rw [h, Ideal.mem_bot] at this
  exact hw0 (by simpa using congrArg TrivSqZeroExt.snd this)

theorem f_ne_bot (W : Submodule K (Fin n → K)) : f W ≠ ⊥ := by
  unfold f
  split_ifs with h
  · exact top_ne_bot
  · exact J_ne_bot W h

theorem f_inj : Function.Injective (f (K := K) (n := n)) := by
  intro W1 W2 h
  unfold f at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact absurd (h ▸ Submodule.mem_top : (1 : R K n) ∈ J W2) (one_notMem_J W2)
  · exact absurd (h ▸ Submodule.mem_top : (1 : R K n) ∈ J W1) (one_notMem_J W1)
  · exact J_inj _ _ h

theorem f_surj (I : Ideal (R K n)) (hI : I ≠ ⊥) : ∃ W, f W = I := by
  by_cases hu : ∃ x ∈ I, x.fst ≠ 0
  · obtain ⟨x, hx, hx0⟩ := hu
    refine ⟨⊥, ?_⟩
    unfold f
    rw [if_pos rfl, eq_comm, Ideal.eq_top_iff_one]
    have : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hx0)
    exact Ideal.eq_top_iff_one _ |>.mp (Ideal.eq_top_of_isUnit_mem _ hx this)
  · push Not at hu
    let W : Submodule K (Fin n → K) :=
      { carrier := {w | TrivSqZeroExt.inr w ∈ I}
        add_mem' := by
          intro a b ha hb
          simpa [TrivSqZeroExt.inr_add] using I.add_mem ha hb
        zero_mem' := by simp
        smul_mem' := by
          intro c w hw
          have := I.mul_mem_left (TrivSqZeroExt.inl c) hw
          simpa [TrivSqZeroExt.inl_mul_inr] using this }
    have hJ : J W = I := by
      ext x
      rw [mem_J]
      constructor
      · rintro ⟨h1, h2⟩
        have : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext h1 rfl
        rw [this]; exact h2
      · intro hx
        have h1 := hu x hx
        refine ⟨h1, ?_⟩
        have : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext h1 rfl
        show TrivSqZeroExt.inr x.snd ∈ I
        rw [← this]; exact hx
    have hW : W ≠ ⊥ := by
      intro h
      apply hI
      rw [← hJ, h]
      ext x
      rw [mem_J, Ideal.mem_bot]
      constructor
      · rintro ⟨h1, h2⟩
        rw [Submodule.mem_bot] at h2
        exact TrivSqZeroExt.ext h1 h2
      · rintro rfl; exact ⟨rfl, Submodule.zero_mem _⟩
    refine ⟨W, ?_⟩
    unfold f
    rw [if_neg hW, hJ]

end OMA.P329900

open OMA.P329900 in
theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  intro K _ _ n _
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun W => (⟨f W, f_ne_bot W⟩ : {I : Ideal (R K n) // I ≠ ⊥})) ⟨?_, ?_⟩)
  · intro a b h
    exact f_inj (congrArg Subtype.val h)
  · rintro ⟨I, hI⟩
    obtain ⟨W, hW⟩ := f_surj I hI
    exact ⟨W, Subtype.ext hW⟩
