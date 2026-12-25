import OMAStatements.S_mo_220634
import Mathlib

namespace OMA_H_S

open OMA.S_mo_220634

variable {K : Type} [Field K] [Algebra ℂ K]

lemma dlog_div (a b : Kˣ) (v : Derivation ℂ K K) :
    dlog (a / b) v = dlog a v - dlog b v := by
  have ha : (a : K) ≠ 0 := a.ne_zero
  have hb : (b : K) ≠ 0 := b.ne_zero
  unfold dlog
  rw [Units.val_div_eq_div_val, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

lemma dd {ι M : Type} [AddCommGroup M] {n : ℕ} (c : (Fin (n + 1) → ι) → M) :
    d (d c) = 0 := by
  funext σ
  unfold d
  simp only [Finset.smul_sum, smul_smul, Pi.zero_apply]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ => 
    if h : (p.2 : ℕ) < (p.1 : ℕ) then (p.2.castSucc, p.1.pred (by
      intro e; rw [e] at h; simp at h))
    else (p.2.succ, p.1.castPred (by
      intro e; rw [e] at h; simp at h))) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    dsimp only
    split_ifs with h
    · have hi : i ≠ 0 := by intro e; rw [e] at h; simp at h
      have e1 : (σ ∘ j.castSucc.succAbove) ∘ (i.pred hi).succAbove = (σ ∘ i.succAbove) ∘ j.succAbove := by
        funext x
        have key := Fin.succAbove_succAbove_succAbove_predAbove i j x
        rw [Fin.succAbove_of_castSucc_lt i j (by simpa [Fin.lt_def] using h),
          Fin.predAbove_of_castSucc_lt j i (by simpa [Fin.lt_def] using h)] at key
        exact congrArg σ key
      rw [e1, ← add_smul]
      have : (-1 : ℤ) ^ (i : ℕ) * (-1) ^ (j : ℕ) + (-1) ^ (j.castSucc : ℕ) * (-1) ^ ((i.pred hi) : ℕ) = 0 := by
        have : (i : ℕ) = (i.pred hi : ℕ) + 1 := by
          have : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
          simp; omega
        rw [this, Fin.val_castSucc, pow_succ]; ring
      rw [this, zero_smul]
    · have hi : i ≠ Fin.last _ := by
        intro e; rw [e] at h; simp at h
      have e1 : (σ ∘ j.succ.succAbove) ∘ (i.castPred hi).succAbove = (σ ∘ i.succAbove) ∘ j.succAbove := by
        funext x
        have key := Fin.succAbove_succAbove_succAbove_predAbove i j x
        rw [Fin.succAbove_of_le_castSucc i j (by simp [Fin.le_def]; omega),
          Fin.predAbove_of_le_castSucc j i (by simp [Fin.le_def]; omega)] at key
        exact congrArg σ key
      rw [e1, ← add_smul]
      have : (-1 : ℤ) ^ (i : ℕ) * (-1) ^ (j : ℕ) + (-1) ^ (j.succ : ℕ) * (-1) ^ ((i.castPred hi) : ℕ) = 0 := by
        rw [Fin.val_succ, Fin.coe_castPred, pow_succ]; ring
      rw [this, zero_smul]
  · rintro ⟨i, j⟩ _ _
    dsimp only
    split_ifs with h
    · intro e
      have := congrArg (fun p => (p.1 : ℕ)) e
      simp at this; omega
    · intro e
      have := congrArg (fun p => (p.1 : ℕ)) e
      simp at this; omega
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨i, j⟩ _
    dsimp only
    by_cases h : (j : ℕ) < (i : ℕ)
    · rw [dif_pos h]
      dsimp only
      rw [dif_neg (by simp; omega)]
      simp
    · rw [dif_neg h]
      dsimp only
      rw [dif_pos (by simp; omega)]
      simp

end OMA_H_S

open OMA.S_mo_220634 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_220634.main := by
  intro K _ _ ι h
  have p1 : ∀ i j (v : Derivation ℂ K K), split h j v - split h i v = (c1 h i j v, 0) := by
    intro i j v
    simp [split, c1, dlog_div]
  refine ⟨p1, ?_, ?_⟩
  · intro i j k v
    simp only [c1, dlog_div]; ring
  intro n θ hθ
  have lift : ∀ (L : (Fin (n + 1) → ι) → K × Derivation ℂ K K), (∀ σ, (L σ).2 = θ σ) →
      ∀ a : (Fin (n + 1) → ι) → K, (∀ σ, (L σ).1 = dlog (h (σ 0)) (θ σ) + a σ) →
      d L = fun σ => (cup h θ σ + d a σ, (0 : Derivation ℂ K K)) := by
    intro L hL a ha
    funext σ
    have h2 : (d L σ).2 = 0 := by
      have := congrFun hθ σ
      simp only [d, Pi.zero_apply] at this ⊢
      rw [Prod.snd_sum]
      simpa only [Prod.smul_snd, hL] using this
    refine Prod.ext ?_ h2
    have h0 := congrArg (fun D : Derivation ℂ K K => dlog (h (σ 1)) D) (congrFun hθ σ)
    have z : dlog (h (σ 1)) (0 : Derivation ℂ K K) = 0 := by simp [dlog]
    simp only [Pi.zero_apply, z] at h0
    let φ : Derivation ℂ K K →+ K :=
      { toFun := fun D => dlog (h (σ 1)) D
        map_zero' := z
        map_add' := fun x y => by simp [dlog, add_div] }
    change φ (d θ σ) = 0 at h0
    simp only [d, map_sum, map_zsmul] at h0
    show (d L σ).1 = cup h θ σ + d a σ
    simp only [d]
    rw [Prod.fst_sum]
    simp only [Prod.smul_fst, ha, smul_add, Finset.sum_add_distrib]
    congr 1
    rw [Fin.sum_univ_succ] at h0 ⊢
    have e : ∀ k : Fin (n + 1), (σ ∘ k.succ.succAbove) 0 = σ 0 := by
      intro k; simp [Function.comp]
    have e' : ∀ k : Fin (n + 1), dlog (h ((σ ∘ k.succ.succAbove) 0)) (θ (σ ∘ k.succ.succAbove))
        = φ (θ (σ ∘ k.succ.succAbove)) - c1 h (σ 0) (σ 1) (θ (σ ∘ k.succ.succAbove)) := by
      intro k
      rw [e]
      show _ = dlog (h (σ 1)) _ - _
      simp [c1, dlog_div]
    have e0 : (σ ∘ (0 : Fin (n + 2)).succAbove) = σ ∘ Fin.succ := by
      funext x; simp
    have e00 : (σ ∘ Fin.succ) 0 = σ 1 := rfl
    simp only [e', smul_sub, Finset.sum_sub_distrib, e0, e00, Fin.val_zero, pow_zero, one_smul] at h0 ⊢
    have hc : ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k.succ : ℕ) • c1 h (σ 0) (σ 1) (θ (σ ∘ k.succ.succAbove))
        = - cup h θ σ := by
      have := congrArg (fun D : Derivation ℂ K K => c1 h (σ 0) (σ 1) D) (congrFun hθ σ)
      let ψ : Derivation ℂ K K →+ K :=
        { toFun := fun D => c1 h (σ 0) (σ 1) D
          map_zero' := by simp [c1, dlog]
          map_add' := fun x y => by simp [c1, dlog, add_div] }
      change ψ (d θ σ) = ψ 0 at this
      simp only [d, map_sum, map_zsmul, map_zero] at this
      rw [Fin.sum_univ_succ, e0] at this
      simp only [Fin.val_zero, pow_zero, one_smul] at this
      exact eq_neg_of_add_eq_zero_right this
    rw [hc]
    have : φ (θ (σ ∘ Fin.succ)) = dlog (h (σ 1)) (θ (σ ∘ Fin.succ)) := rfl
    rw [this] at h0
    rw [sub_neg_eq_add, ← add_assoc, h0, zero_add]
  have q1 : d (fun σ => split h (σ 0) (θ σ)) = (fun σ => (cup h θ σ, (0 : Derivation ℂ K K))) := by
    rw [lift (fun σ => split h (σ 0) (θ σ)) (fun _ => rfl) 0 (fun σ => by simp [split])]
    funext σ; simp [d]
  refine ⟨q1, ?_, ?_⟩
  · have := dd (fun σ => split h (σ 0) (θ σ))
    rw [q1] at this
    funext σ
    have := congrArg Prod.fst (congrFun this σ)
    simp only [d] at this ⊢
    rw [Prod.fst_sum] at this
    simpa using this
  · intro L hL
    exact ⟨fun σ => (L σ).1 - dlog (h (σ 0)) (θ σ), lift L hL _ (fun σ => by ring)⟩
