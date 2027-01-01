import OMAStatements.S_oeis_a053168_c2
import Mathlib

namespace RotSym
open OMA.S_oeis_a053168_c2

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma dist_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : distance f (affine 0 0) = weight f := by
  unfold distance weight
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have : affine (0 : Fin n → ZMod 2) 0 x = 0 := by simp [affine]
  rw [this]
  rcases z2 (f x) with h | h <;> rw [h] <;> decide

lemma nl_le {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : nonlin f ≤ weight f := by
  rw [← dist_zero]
  exact ciInf_le (OrderBot.bddBelow _) ((0, 0) : (Fin n → ZMod 2) × ZMod 2)

lemma weight_mono {n : ℕ} (T : Finset (Fin n)) :
    weight (fun x => ∏ j ∈ T, x j) * 2 ^ T.card = 2 ^ n := by
  have h : (Finset.univ.filter fun x : Fin n → ZMod 2 => ∏ j ∈ T, x j = 1) =
      Fintype.piFinset (fun j => if j ∈ T then ({1} : Finset (ZMod 2)) else Finset.univ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      split_ifs with hj
      · rcases z2 (x j) with h0 | h0
        · rw [Finset.prod_eq_zero hj h0] at h; exact absurd h (by decide)
        · simp [h0]
      · simp
    · intro h
      refine Finset.prod_eq_one fun j hj => ?_
      have := h j
      rw [if_pos hj] at this
      simpa using this
  unfold weight
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ j, (if j ∈ T then ({1} : Finset (ZMod 2)) else Finset.univ).card = if j ∈ T then 1 else 2 := by
    intro j; split_ifs <;> simp [ZMod.card]
  simp only [h2]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, one_mul]
  rw [← pow_add]
  congr 1
  have e : (Finset.univ.filter fun j => j ∉ T) = Tᶜ := by ext; simp
  rw [e, Finset.card_compl, Fintype.card_fin]
  have := Finset.card_le_univ T
  rw [Fintype.card_fin] at this
  omega

lemma weight_rot {n : ℕ} [NeZero n] (S : Finset (Fin n)) : weight (rot S) * 2 ^ S.card ≤ n * 2 ^ n := by
  have h1 : (Finset.univ.filter fun x => rot S x = 1) ⊆
      (orbit S).biUnion fun T => Finset.univ.filter fun x : Fin n → ZMod 2 => ∏ j ∈ T, x j = 1 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    by_contra hc
    push Not at hc
    have : rot S x = 0 := Finset.sum_eq_zero fun T hT => (z2 _).resolve_right (hc T hT)
    rw [this] at hx
    exact absurd hx (by decide)
  have h2 : weight (rot S) ≤ ∑ T ∈ orbit S, weight (fun x => ∏ j ∈ T, x j) :=
    (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h3 : ∀ T ∈ orbit S, T.card = S.card := by
    intro T hT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hT
    exact Finset.card_image_of_injective _ (add_left_injective i)
  have h4 : (orbit S).card ≤ n := by
    refine Finset.card_image_le.trans ?_
    simp
  calc _ ≤ (∑ T ∈ orbit S, weight (fun x => ∏ j ∈ T, x j)) * 2 ^ S.card := Nat.mul_le_mul_right _ h2
    _ = ∑ T ∈ orbit S, 2 ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [← h3 T hT, weight_mono]
    _ = (orbit S).card * 2 ^ n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ h4

lemma weight_affine {n : ℕ} (w : Fin n → ZMod 2) (c : ZMod 2) (h : ¬ (w = 0 ∧ c = 0)) :
    2 ^ n ≤ 2 * weight (affine w c) := by
  have tot : (Finset.univ.filter fun x => affine w c x = 1).card +
      (Finset.univ.filter fun x => ¬ affine w c x = 1).card = 2 ^ n := by
    rw [Finset.card_filter_add_card_filter_not]
    simp [ZMod.card]
  by_cases hw : w = 0
  · have hc : c = 1 := (z2 c).resolve_left fun h0 => h ⟨hw, h0⟩
    have : ∀ x, affine w c x = 1 := by intro x; simp [affine, hw, hc]
    simp only [this, not_true, Finset.filter_false, Finset.card_empty] at tot
    unfold weight
    simp only [this]
    omega
  · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra hc; push Not at hc; exact hw (funext hc)
    have hj1 := (z2 (w j)).resolve_left hj
    have key : ∀ x, affine w c (x + Pi.single j 1) = affine w c x + 1 := by
      intro x
      simp only [affine, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j (f := fun i => w i * (Pi.single j 1 : Fin n → ZMod 2) i)]
      · simp [hj1, add_assoc]
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    have le : (Finset.univ.filter fun x => ¬ affine w c x = 1).card ≤
        (Finset.univ.filter fun x => affine w c x = 1).card := by
      refine Finset.card_le_card_of_injOn (fun x => x + Pi.single j 1) ?_ ((add_left_injective _).injOn)
      intro x hx
      have hx' : ¬ affine w c x = 1 := by simpa using hx
      have : affine w c (x + Pi.single j 1) = 1 := by
        rw [key, (z2 _).resolve_right hx', zero_add]
      simpa using this
    unfold weight
    omega

lemma tri {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) : weight g ≤ weight f + distance f g := by
  unfold weight distance
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
  by_cases h : f x = 1
  · exact Or.inl h
  · right; rw [hx]; exact h

lemma eq_case (n : ℕ) [NeZero n] (S : Finset (Fin n)) (h : 4 * n ≤ 2 ^ S.card) :
    nonlin (rot S) = weight (rot S) := by
  refine le_antisymm (nl_le _) (le_ciInf fun p => ?_)
  obtain ⟨w, c⟩ := p
  by_cases h0 : w = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact (dist_zero _).ge
  · have h1 := weight_affine w c h0
    have h2 := tri (rot S) (affine w c)
    have h3 := weight_rot S
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have h4 : 4 * weight (rot S) ≤ 2 ^ n := by
      refine Nat.le_of_mul_le_mul_left ?_ hn
      calc n * (4 * weight (rot S)) = weight (rot S) * (4 * n) := by ring
        _ ≤ weight (rot S) * 2 ^ S.card := Nat.mul_le_mul_left _ h
        _ ≤ _ := h3
    show weight (rot S) ≤ distance (rot S) (affine w c)
    omega

end RotSym

theorem OMA.solution : type_of% @OMA.S_oeis_a053168_c2.main :=
  ⟨by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel, fun _ _ S => RotSym.nl_le _, fun n _ S h => RotSym.eq_case n S h⟩
