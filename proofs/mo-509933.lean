import OMAStatements.S_mo_509933
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_509933

lemma x214b_card1 {k G A : Type} [CommRing k] [Fintype G] [Ring A] [Algebra k A] (c : k)
    (hc : c * (Fintype.card G : k) = 1) (t : A) :
    (Fintype.card G) • (c • t) = t := by
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, mul_comm, hc, one_smul]

lemma x214b_card2 {k G A : Type} [CommRing k] [Fintype G] [Ring A] [Algebra k A] (c : k)
    (hc : c * (Fintype.card G : k) = 1) (t : A) :
    (Fintype.card G) • (c • (c • t)) = c • t := by
  rw [x214b_card1 c hc]

lemma x214b_card3 {k G A : Type} [CommRing k] [Fintype G] [Ring A] [Algebra k A] (c : k)
    (hc : c * (Fintype.card G : k) = 1) (t : A) :
    c • c • ((Fintype.card G) • t) = c • t := by
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, smul_smul]
  congr 1
  linear_combination c * hc

lemma x214b_right {k G A : Type} [CommRing k] [Group G] [Fintype G]
    [Ring A] [Algebra k A] [MulSemiringAction G A] [SMulCommClass G k A] (c : k)
    (x : G → A) : skewMul x (reynoldsElem (k := k) c) = fun _ => c • ∑ g : G, x g := by
  funext j
  simp only [skewMul, reynoldsElem, smul_comm _ c (1 : A), smul_one, Finset.smul_sum,
    mul_smul_comm, mul_one]

lemma x214b_left {k G A : Type} [CommRing k] [Group G] [Fintype G]
    [Ring A] [Algebra k A] [MulSemiringAction G A] [SMulCommClass G k A] (c : k)
    (y : G → A) : skewMul (reynoldsElem (k := k) c) y = fun j => c • ∑ g : G, g • y (g⁻¹ * j) := by
  funext j
  simp only [skewMul, reynoldsElem, Finset.smul_sum, smul_mul_assoc, one_mul]

lemma x214b_inv {k G A : Type} [CommRing k] [Group G] [Fintype G]
    [Ring A] [Algebra k A] [MulSemiringAction G A] [SMulCommClass G k A] (c : k)
    (y : A) (h : G) : h • (c • ∑ g : G, g • y) = c • ∑ g : G, g • y := by
  rw [smul_comm, Finset.smul_sum]
  congr 1
  simp only [← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)

theorem OMA.solution : type_of% @OMA.S_mo_509933.main := by
  intro k G A _ _ _ _ _ _ _ _ c hc
  intro e Corner Inv Φ Ψ
  have hR := x214b_right (k := k) (G := G) (A := A) c
  have hL := x214b_left (k := k) (G := G) (A := A) c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show skewMul (reynoldsElem c) (reynoldsElem c) = reynoldsElem c
    rw [hR]; funext j
    simp only [reynoldsElem, Finset.sum_const, Finset.card_univ]
    rw [x214b_card1 c hc]
  · intro a ha
    refine ⟨?_, ?_⟩
    · show skewMul (skewEmbed a) (reynoldsElem c) = _
      rw [hR]; funext j
      simp [skewEmbed, Φ]
    · show skewMul (reynoldsElem c) (skewEmbed a) = _
      rw [hL]; funext j
      simp only [skewEmbed, Φ]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp [ha j]
      · intro b _ hb
        have : b⁻¹ * j ≠ 1 := by
          intro h; apply hb; rw [inv_mul_eq_one] at h; exact h
        simp [this]
      · simp
  · intro a ha
    refine ⟨?_, ?_⟩
    · show skewMul (reynoldsElem c) (fun _ => c • a) = fun _ => c • a
      have ha' : ∀ g : G, g • a = a := ha
      rw [hL]; funext j
      simp only [smul_comm _ c a, ha', Finset.sum_const, Finset.card_univ]
      rw [x214b_card3 c hc]
    · show skewMul (fun _ => c • a) (reynoldsElem c) = fun _ => c • a
      rw [hR]; funext j
      simp only [Finset.sum_const, Finset.card_univ]
      rw [x214b_card1 c hc]
  · intro x hx
    obtain ⟨h1, h2⟩ := hx
    change skewMul (reynoldsElem c) x = x at h1
    change skewMul x (reynoldsElem c) = x at h2
    rw [hR] at h2
    have hxk : ∀ j, x j = c • ∑ g : G, x g := fun j => (congrFun h2 j).symm
    set y := ∑ g : G, x g with hy
    rw [hL] at h1
    have e1 : c • y = c • (c • ∑ g : G, g • y) := by
      have := congrFun h1 1
      rw [hxk 1] at this
      rw [← this]
      congr 1
      simp only [hxk, smul_comm _ c y, Finset.smul_sum]
    have e2 : y = c • ∑ g : G, g • y := by
      have : y = (Fintype.card G) • (c • y) := by
        conv_lhs => rw [hy]
        simp only [hxk, Finset.sum_const, Finset.card_univ]
      conv_lhs => rw [this]
      rw [e1, x214b_card2 c hc]
    show ∀ g : G, g • y = y
    intro h
    rw [e2]
    exact x214b_inv c y h
  · intro a _
    show ∑ g : G, c • a = a
    simp only [Finset.sum_const, Finset.card_univ]
    exact x214b_card1 c hc a
  · intro x hx
    obtain ⟨_, h2⟩ := hx
    change skewMul x (reynoldsElem c) = x at h2
    rw [hR] at h2
    exact h2
  · funext j; simp [Φ]
  · rfl
  · intro a b; funext j; simp [Φ, smul_add]
  · intro r a; funext j; simp [Φ, smul_comm c r a]
  · intro a _ b hb
    show skewMul (fun _ => c • a) (fun _ => c • b) = fun _ => c • (a * b)
    have hb' : ∀ g : G, g • b = b := hb
    funext j
    simp only [skewMul, smul_comm _ c b, hb', Finset.sum_const, Finset.card_univ,
      smul_mul_smul_comm]
    rw [← x214b_card2 c hc (a * b), smul_smul]
