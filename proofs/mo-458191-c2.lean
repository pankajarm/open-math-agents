import OMAStatements.S_mo_458191_c2
import Mathlib

namespace HookPair
open Matrix OMA.S_mo_458191_c2

variable {K : Type} [Field K]

lemma mem_specht {n : ℕ} (x : Fin n → K) : x ∈ Specht K n ↔ ∑ i, x i = 0 := by
  simp [Specht]

lemma diff_mem {n : ℕ} (i j : Fin n) :
    (Pi.single i 1 - Pi.single j 1 : Fin n → K) ∈ Specht K n := by
  rw [mem_specht]; simp [Finset.sum_sub_distrib]

lemma perp_const {n : ℕ} {x : Fin n → K} (h : ∀ y ∈ Specht K n, x ⬝ᵥ y = 0) (i j : Fin n) :
    x i = x j := by
  have := h _ (diff_mem i j)
  rw [dotProduct_sub, dotProduct_single_one, dotProduct_single_one] at this
  exact sub_eq_zero.mp this

lemma const_perp {n : ℕ} {x : Fin n → K} (h : ∀ i j, x i = x j) :
    ∀ y ∈ Specht K n, x ⬝ᵥ y = 0 := by
  intro y hy
  rw [mem_specht] at hy
  rcases n with _ | n
  · simp [dotProduct]
  · have : x = fun _ => x 0 := funext fun i => h i 0
    rw [this]
    simp only [dotProduct, ← Finset.mul_sum, hy, mul_zero]

lemma finrank_specht (m : ℕ) : Module.finrank K (Specht K (m + 1)) = m := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (∑ i, LinearMap.proj i : (Fin (m + 1) → K) →ₗ[K] K)
  have hs : LinearMap.range (∑ i, LinearMap.proj i : (Fin (m + 1) → K) →ₗ[K] K) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Pi.single 0 c, by simp⟩
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  unfold Specht
  omega

lemma finrank_radical (p : ℕ) [CharP K p] (m : ℕ) :
    Module.finrank K (radical (Specht K (m + 1))) = if p ∣ m + 1 then 1 else 0 := by
  have hp : ((m + 1 : ℕ) : K) = 0 ↔ p ∣ m + 1 := CharP.cast_eq_zero_iff K p (m + 1)
  split_ifs with h
  · have h1 : (fun _ => 1 : Fin (m + 1) → K) ∈ Specht K (m + 1) := by
      rw [mem_specht]; simpa using hp.mpr h
    have e : radical (Specht K (m + 1)) = Submodule.span K {⟨_, h1⟩} := by
      ext x
      rw [Submodule.mem_span_singleton]
      constructor
      · intro hx
        refine ⟨x.1 0, Subtype.ext (funext fun i => ?_)⟩
        simpa using perp_const hx 0 i
      · rintro ⟨c, rfl⟩
        exact const_perp (by simp)
    rw [e]
    apply finrank_span_singleton
    intro h0
    have := congrFun (congrArg Subtype.val h0) 0
    simp at this
  · have e : radical (Specht K (m + 1)) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have c := perp_const hx
      have s := (mem_specht _).mp x.2
      have : ((m + 1 : ℕ) : K) * x.1 0 = 0 := by
        rw [← s, Finset.sum_congr rfl fun i _ => c i 0]; simp
      have z := (mul_eq_zero.mp this).resolve_left (fun q => h (hp.mp q))
      rw [Submodule.mem_bot]
      exact Subtype.ext (funext fun i => (c i 0).trans z)
    rw [e, finrank_bot]

lemma gram_apply (m : ℕ) (i j : Fin m) :
    basisVec K m i ⬝ᵥ basisVec K m j = (if i = j then 1 else 0) + 1 := by
  simp [basisVec, Pi.single_apply, dotProduct_sub, Fin.succ_ne_zero, eq_comm]

lemma gram_mulVec (m : ℕ) (v : Fin m → K) (i : Fin m) :
    ((Matrix.of fun i j => basisVec K m i ⬝ᵥ basisVec K m j) *ᵥ v) i = v i + ∑ j, v j := by
  change ∑ j, (basisVec K m i ⬝ᵥ basisVec K m j) * v j = _
  simp_rw [gram_apply]
  simp [add_mul, Finset.sum_add_distrib]

lemma finrank_gram (p : ℕ) [CharP K p] (m : ℕ) (hm : 1 ≤ m) :
    (Matrix.of fun i j => basisVec K m i ⬝ᵥ basisVec K m j).rank =
      (if p ∣ m + 1 then m - 1 else m) := by
  have hp : ((m + 1 : ℕ) : K) = 0 ↔ p ∣ m + 1 := CharP.cast_eq_zero_iff K p (m + 1)
  set M := (Matrix.of fun i j => basisVec K m i ⬝ᵥ basisVec K m j) with hM
  have rn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at rn
  have hk : ∀ v, v ∈ LinearMap.ker M.mulVecLin ↔ ∀ i, v i + ∑ j, v j = 0 := by
    intro v
    rw [LinearMap.mem_ker, funext_iff]
    exact forall_congr' fun i => by rw [mulVecLin_apply, hM, gram_mulVec]; rfl
  have i0 : Fin m := ⟨0, hm⟩
  unfold Matrix.rank
  split_ifs with h
  · have e : LinearMap.ker M.mulVecLin = Submodule.span K {fun _ => 1} := by
      ext v
      rw [hk, Submodule.mem_span_singleton]
      constructor
      · intro hv
        refine ⟨v i0, funext fun i => ?_⟩
        simpa using (add_right_cancel ((hv i0).trans (hv i).symm))
      · rintro ⟨c, rfl⟩ i
        have := hp.mpr h
        push_cast at this
        simp
        linear_combination c * this
    have d : Module.finrank K (LinearMap.ker M.mulVecLin) = 1 := by
      rw [e]
      apply finrank_span_singleton
      intro h0
      simpa using congrFun h0 i0
    omega
  · have e : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [hk] at hv
      have s : ((m + 1 : ℕ) : K) * ∑ j, v j = 0 := by
        have := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => hv i
        rw [Finset.sum_add_distrib] at this
        simp at this
        push_cast
        linear_combination this
      have z := (mul_eq_zero.mp s).resolve_left (fun q => h (hp.mp q))
      rw [Submodule.mem_bot]
      funext i
      simpa [z] using hv i
    rw [e, finrank_bot] at rn
    omega

lemma submodule_thm (m : ℕ) (W : Submodule K (Fin (m + 1) → K)) (hW : W ≤ Specht K (m + 1))
    (hg : ∀ (g : Equiv.Perm (Fin (m + 1))), ∀ w ∈ W, w ∘ g ∈ W) :
    W = Specht K (m + 1) ∨ ∀ w ∈ W, ∀ y ∈ Specht K (m + 1), w ⬝ᵥ y = 0 := by
  by_cases h : ∀ w ∈ W, ∀ i j, w i = w j
  · exact Or.inr fun w hw => const_perp (h w hw)
  · left
    push Not at h
    obtain ⟨w, hw, i, j, hij⟩ := h
    have hne : i ≠ j := fun e => hij (by rw [e])
    have h1 : (Pi.single i 1 - Pi.single j 1 : Fin (m + 1) → K) ∈ W := by
      have := W.smul_mem (w i - w j)⁻¹ (W.sub_mem hw (hg (Equiv.swap i j) w hw))
      convert this using 1
      funext k
      have hd : w i - w j ≠ 0 := sub_ne_zero.mpr hij
      have hd' : w j - w i = -(w i - w j) := by ring
      by_cases a : k = i
      · subst a; simp [hne, hd]
      · by_cases b : k = j
        · subst b
          simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, Equiv.swap_apply_right,
            Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, smul_eq_mul]
          rw [hd', mul_neg, inv_mul_cancel₀ hd, zero_sub]
        · simp [a, b, Equiv.swap_apply_of_ne_of_ne a b]
    have h2 : ∀ k, (Pi.single k 1 - Pi.single 0 1 : Fin (m + 1) → K) ∈ W := by
      intro k
      by_cases hk : k = 0
      · subst hk; simp
      obtain ⟨g, g1, g2⟩ : ∃ g : Equiv.Perm (Fin (m + 1)), g k = i ∧ g 0 = j := by
        refine ⟨(Equiv.swap k i).trans (Equiv.swap (Equiv.swap k i 0) j), ?_, by simp⟩
        simp only [Equiv.trans_apply, Equiv.swap_apply_left]
        apply Equiv.swap_apply_of_ne_of_ne _ hne
        intro e
        have := congrArg (Equiv.swap k i) e
        simp at this
        exact hk this
      have := hg g _ h1
      convert this using 1
      funext l
      have e1 : (g l = i) ↔ l = k := by rw [← g1]; exact g.injective.eq_iff
      have e2 : (g l = j) ↔ l = 0 := by rw [← g2]; exact g.injective.eq_iff
      simp [Pi.single_apply, e1, e2]
    refine le_antisymm hW fun x hx => ?_
    rw [mem_specht] at hx
    have : x = ∑ k, x k • (Pi.single k 1 - Pi.single 0 1 : Fin (m + 1) → K) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hx, zero_smul, sub_zero]
      funext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact W.sum_mem fun k _ => W.smul_mem _ (h2 k)

end HookPair

open HookPair OMA.S_mo_458191_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_458191_c2.main := by
  intro p _ K _ _ m hm
  refine ⟨?_, fun i => diff_mem _ _, finrank_gram p m hm, submodule_thm m⟩
  have h := Submodule.finrank_quotient_add_finrank (radical (Specht K (m + 1)))
  rw [finrank_radical p m, finrank_specht] at h
  split_ifs at h ⊢ <;> omega
