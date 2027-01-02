import OMAStatements.S_mo_316377_c2
import Mathlib

namespace P_mo_316377


theorem T :
    ∀ (G : Type) [Group G] (F : G → ℝ → ℝ) (c : G → G → ℤ),
      (∀ g, StrictMono (F g)) → (∀ g, 0 ≤ F g 0 ∧ F g 0 < 1) →
      (∀ g x, F g (x + 1) = F g x + 1) →
      (∀ g h x, F g (F h x) = F (g * h) x + c g h) →
      ((∃ (b : G → ℤ) (B : ℤ), (∀ g, |b g| ≤ B) ∧ ∀ g h, c g h = b g + b h - b (g * h)) ↔
        ∃ x : ℝ, ∀ g, ∃ n : ℤ, F g x = x + n) := by
  intro G _ F c hm h0 h1 hc
  have hn : ∀ g x (n : ℕ), F g (x + n) = F g x + n := by
    intro g x n
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, h1, ih, add_assoc]
  have hz : ∀ g x (n : ℤ), F g (x + n) = F g x + n := by
    intro g x n
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact_mod_cast hn g x m
    · have := hn g (x + ((-(m:ℤ) : ℤ) : ℝ)) m
      push_cast at this ⊢
      rw [neg_add_cancel_right] at this
      linarith
  constructor
  · rintro ⟨b, B, hB, hb⟩
    let T : G → ℝ → ℝ := fun g x => F g x - b g
    have Tm : ∀ g, StrictMono (T g) := fun g x y hxy => sub_lt_sub_right (hm g hxy) _
    have Tc : ∀ g h x, T g (T h x) = T (g * h) x := by
      intro g h x
      have e := hz g (F h x) (-(b h))
      have e2 := hc g h x
      have e3 : ((c g h : ℤ) : ℝ) = b g + b h - b (g * h) := by exact_mod_cast hb g h
      change F g (F h x - b h) - b g = F (g * h) x - b (g * h)
      push_cast at e
      rw [sub_eq_add_neg (F h x), e, e2, e3]; ring
    have T1 : ∀ x, T 1 x = x := fun x => (Tm 1).injective (by rw [Tc, one_mul])
    have bd : BddAbove (Set.range fun g => T g 0) := by
      refine ⟨1 + B, ?_⟩
      rintro _ ⟨g, rfl⟩
      have h3 : -(B:ℝ) ≤ b g := by exact_mod_cast (abs_le.1 (hB g)).1
      change F g 0 - b g ≤ _
      linarith [(h0 g).2]
    have ge : ∀ h, (⨆ g, T g 0) ≤ T h (⨆ g, T g 0) := by
      intro h
      refine ciSup_le fun g => ?_
      have : T g 0 = T h (T (h⁻¹ * g) 0) := by rw [Tc, mul_inv_cancel_left]
      rw [this]
      exact (Tm h).monotone (le_ciSup bd (h⁻¹ * g))
    refine ⟨⨆ g, T g 0, fun g => ⟨b g, ?_⟩⟩
    have le : T g (⨆ g, T g 0) ≤ ⨆ g, T g 0 := by
      have := (Tm g).monotone (ge g⁻¹)
      rwa [Tc, mul_inv_cancel, T1] at this
    have := le_antisymm le (ge g)
    change F g _ - b g = _ at this
    linarith
  · rintro ⟨x, hx⟩
    choose n hnx using hx
    refine ⟨n, 2, fun g => ?_, fun g h => ?_⟩
    · have a1 := (hm g).monotone (Int.floor_le x)
      have a2 := (hm g).monotone (Int.lt_floor_add_one x).le
      have a3 := hz g 0 ⌊x⌋
      have a4 := hz g 0 (⌊x⌋ + 1)
      rw [zero_add] at a3 a4
      push_cast at a4
      rw [a3, hnx] at a1
      rw [a4, hnx] at a2
      have a5 := Int.floor_le x
      have a6 := Int.lt_floor_add_one x
      obtain ⟨b1, b2⟩ := h0 g
      have c1 : (n g : ℝ) < 3 := by linarith
      have c2 : (-2 : ℝ) < n g := by linarith
      have c1 : n g < 3 := by exact_mod_cast c1
      have c2 : -2 < n g := by exact_mod_cast c2
      rw [abs_le]; omega
    · have e := hc g h x
      rw [hnx h, hz, hnx g, hnx (g * h)] at e
      have : (c g h : ℝ) = n g + n h - n (g * h) := by linarith
      exact_mod_cast this

end P_mo_316377

theorem OMA.solution : type_of% @OMA.S_mo_316377_c2.main := P_mo_316377.T
