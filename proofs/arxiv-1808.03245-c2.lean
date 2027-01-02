import OMAStatements.S_arxiv_1808_03245_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
open OMA.S_arxiv_1808_03245_c2

private theorem count_le {d k : ℕ} (p : Parts d k) : count p ≤ weight p := by
  exact Finset.sum_le_sum (fun i _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos i.val))

private def switch {d : ℕ} (p : Colored d) : Colored d := (p.1,p.2.2,p.2.1)

private theorem flips {d : ℕ} (p : Colored d) :
    mass (switch p) = mass p ∧ charge (switch p) = - charge p := by
  unfold mass charge switch
  dsimp
  constructor <;> omega

private theorem pal (d j : ℤ) : hilb d (-j) = hilb d j := by
  unfold hilb
  split
  · rfl
  · congr 1
    apply Fintype.card_congr
    refine { toFun := fun p => ⟨switch p.val, ?_⟩
             invFun := fun p => ⟨switch p.val, ?_⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }
    · rw [(flips _).1, (flips _).2, p.property.2, neg_neg]
      exact ⟨p.property.1,rfl⟩
    · rw [(flips _).1, (flips _).2, p.property.2]
      exact ⟨p.property.1,rfl⟩

private theorem outside (d j : ℤ) (h : d < j ∨ j < -d) : hilb d j = 0 := by
  unfold hilb
  split
  · rfl
  · rw [Int.natCast_eq_zero, Fintype.card_eq_zero_iff]
    refine ⟨fun p => ?_⟩
    obtain ⟨p,hm,hc⟩ := p
    unfold mass at hm
    unfold charge at hc
    have := count_le p.2.1
    have := count_le p.2.2
    omega

private theorem vanish {F : Type} [Field F] (ζ : F) (hz : ζ^2 + ζ + 1 = 0)
    (a : ℤ) (h : a % 3 ≠ 0) : 1 + phase ζ a + (phase ζ a)^2 = 0 := by
  have h12 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h12 with h1 | h2
  · simp only [phase, h1, Int.toNat_one, pow_one]
    exact (show 1 + ζ + ζ^2 = ζ^2 + ζ + 1 by ring).trans hz
  · simp only [phase, h2]
    change 1 + ζ^2 + (ζ^2)^2 = 0
    calc
      _ = (ζ^2 + ζ + 1) * (ζ^2 - ζ + 1) := by ring
      _ = 0 := by rw [hz, zero_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03245_c2.main := by
  intro n W hw t j
  unfold inst
  split
  · next h =>
      have he : 3 * ((n+t+9)/3) - n - 8 = t+1 := by omega
      rw [hw, hw, he]
      refine ⟨?_,pal _ _,outside _ _⟩
      intro F _ _ ζ _
      simp only [phase, h, Int.toNat_zero, pow_zero]
      ring
  · next h =>
      refine ⟨?_,rfl,fun _ => rfl⟩
      intro F _ _ ζ hz
      rw [vanish ζ hz _ h, zero_mul, Int.cast_zero, mul_zero]
