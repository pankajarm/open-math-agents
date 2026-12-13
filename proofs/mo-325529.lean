import OMAStatements.S_mo_325529
import Mathlib

namespace W20d
open OMA.S_mo_325529

theorem round1 (P N : ℤ) (hN : 0 < N) : ∃ k : ℤ, 4 * (P - k * N) ^ 2 ≤ N ^ 2 := by
  have h1 := Int.emod_add_mul_ediv P N
  have h2 := Int.emod_nonneg P hN.ne'
  have h3 := Int.emod_lt_of_pos P hN
  by_cases hr : 2 * (P % N) ≤ N
  · refine ⟨P / N, ?_⟩
    have e : P - P / N * N = P % N := by linarith
    rw [e]; nlinarith
  · refine ⟨P / N + 1, ?_⟩
    have e : P - (P / N + 1) * N = P % N - N := by linarith
    rw [e]; nlinarith

theorem round2 (P N : ℤ) (hN : 0 < N) : ∃ k : ℤ, ((1 + 2 * k) * N + 2 * P) ^ 2 ≤ N ^ 2 := by
  have hN2 : 0 < 2 * N := by linarith
  have h1 := Int.emod_add_mul_ediv (N + 2 * P) (2 * N)
  have h2 := Int.emod_nonneg (N + 2 * P) hN2.ne'
  have h3 := Int.emod_lt_of_pos (N + 2 * P) hN2
  by_cases hr : (N + 2 * P) % (2 * N) ≤ N
  · refine ⟨-((N + 2 * P) / (2 * N)), ?_⟩
    have e : (1 + 2 * -((N + 2 * P) / (2 * N))) * N + 2 * P = (N + 2 * P) % (2 * N) := by
      linarith
    rw [e]; nlinarith
  · refine ⟨-((N + 2 * P) / (2 * N)) - 1, ?_⟩
    have e : (1 + 2 * (-((N + 2 * P) / (2 * N)) - 1)) * N + 2 * P
        = (N + 2 * P) % (2 * N) - 2 * N := by
      linarith
    rw [e]; nlinarith

theorem bez (a b : ℤ) (h : Int.gcd a b = 1) : ∃ c d : ℤ, a * d - b * c = 1 := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
  exact ⟨-v, u, by linear_combination huv⟩

theorem prim_of (a b c d : ℤ) (h : a * d - b * c = 1) : Int.gcd c d = 1 := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  exact ⟨-b, a, by linear_combination h⟩

theorem desc1 (a b : ℤ) (h : Int.gcd a b = 1) (hN : 2 ≤ a ^ 2 + b ^ 2) :
    ∃ c d : ℤ, a * d - b * c = 1 ∧ c ^ 2 + d ^ 2 < a ^ 2 + b ^ 2 := by
  obtain ⟨c0, d0, h0⟩ := bez a b h
  obtain ⟨k, hk⟩ := round1 (a * c0 + b * d0) (a ^ 2 + b ^ 2) (by linarith)
  refine ⟨c0 - k * a, d0 - k * b, by linear_combination h0, ?_⟩
  set N := a ^ 2 + b ^ 2 with hNdef
  have lag : N * ((c0 - k * a) ^ 2 + (d0 - k * b) ^ 2)
      = (a * c0 + b * d0 - k * N) ^ 2 + 1 := by
    rw [hNdef]; linear_combination (a ^ 2 + b ^ 2) * 0 + (a * d0 - b * c0 + 1) * h0
  nlinarith [sq_nonneg (a * c0 + b * d0 - k * N)]

theorem desc2 (a b : ℤ) (h : Int.gcd a b = 1) (hN : 5 ≤ a ^ 2 + b ^ 2) :
    ∃ c d : ℤ, a * d - b * c = 1 ∧ (a + 2 * c) ^ 2 + (b + 2 * d) ^ 2 < a ^ 2 + b ^ 2 := by
  obtain ⟨c0, d0, h0⟩ := bez a b h
  obtain ⟨k, hk⟩ := round2 (a * c0 + b * d0) (a ^ 2 + b ^ 2) (by linarith)
  refine ⟨c0 + k * a, d0 + k * b, by linear_combination h0, ?_⟩
  set N := a ^ 2 + b ^ 2 with hNdef
  set Q := (1 + 2 * k) * N + 2 * (a * c0 + b * d0) with hQdef
  set G := (a + 2 * (c0 + k * a)) ^ 2 + (b + 2 * (d0 + k * b)) ^ 2 with hGdef
  have lag : N * G = Q ^ 2 + 4 := by
    rw [hNdef, hQdef, hGdef]
    linear_combination (4 * (a * d0 - b * c0) + 4) * h0
  by_contra hG
  push_neg at hG
  have hQa : |Q| ≤ N := by
    have := sq_abs Q
    nlinarith [abs_nonneg Q]
  have hQb : N - 1 < |Q| := by
    have := sq_abs Q
    nlinarith [abs_nonneg Q]
  have hQc : |Q| = N := by omega
  have hQ2 : Q ^ 2 = N ^ 2 := by rw [← sq_abs Q, hQc]
  have h4 : N * (G - N) = 4 := by nlinarith
  rcases le_or_gt (G - N) 0 with h5 | h5
  · nlinarith
  · nlinarith

theorem step1_of (α γ : ℤ × ℤ) (h : torusOmega α γ = 1) : TorusDehnStep 1 α γ := by
  have hb : torusOmega α (γ.1 - α.1, γ.2 - α.2) = 1 := by
    unfold torusOmega at h ⊢
    linear_combination h
  refine ⟨(γ.1 - α.1, γ.2 - α.2), Or.inl hb, ?_⟩
  rw [hb]
  ext <;> simp

theorem step2_of (α β : ℤ × ℤ) (h : torusOmega α β = 1) :
    TorusDehnStep 2 α (α.1 + 2 * β.1, α.2 + 2 * β.2) := by
  refine ⟨β, Or.inl h, ?_⟩
  rw [h]
  ext <;> simp

theorem part1 : ∀ α : ℤ × ℤ, Int.gcd α.1 α.2 = 1 →
    Relation.ReflTransGen (TorusDehnStep 1) α (1, 0) := by
  suffices H : ∀ n : ℕ, ∀ a b : ℤ, Int.gcd a b = 1 → a ^ 2 + b ^ 2 ≤ n →
      Relation.ReflTransGen (TorusDehnStep 1) (a, b) (1, 0) by
    intro α h
    exact H (α.1 ^ 2 + α.2 ^ 2).toNat α.1 α.2 h (Int.self_le_toNat _)
  intro n
  induction n with
  | zero =>
    intro a b h hle
    push_cast at hle
    have ha2 : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have ha : a = 0 := by simpa using ha2
    have hb : b = 0 := by simpa using hb2
    subst ha hb
    simp at h
  | succ n ih =>
    intro a b h hle
    by_cases hs : a ^ 2 + b ^ 2 ≤ n
    · exact ih a b h hs
    · by_cases h1 : a ^ 2 + b ^ 2 = 1
      · have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
        have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
        obtain ⟨ha1, ha2⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        have s1 : TorusDehnStep 1 ((0 : ℤ), (-1 : ℤ)) (1, 0) := step1_of _ _ (by decide)
        have s2 : TorusDehnStep 1 ((-1 : ℤ), (0 : ℤ)) (0, -1) := step1_of _ _ (by decide)
        have s3 : TorusDehnStep 1 ((0 : ℤ), (1 : ℤ)) (-1, 0) := step1_of _ _ (by decide)
        interval_cases a <;> interval_cases b <;> norm_num at h1
        · exact Relation.ReflTransGen.head s2 (Relation.ReflTransGen.single s1)
        · exact Relation.ReflTransGen.single s1
        · exact Relation.ReflTransGen.head s3
            (Relation.ReflTransGen.head s2 (Relation.ReflTransGen.single s1))
        · exact Relation.ReflTransGen.refl
      · obtain ⟨c, d, hω, hlt⟩ := desc1 a b h (by
          have : 0 < a ^ 2 + b ^ 2 := by
            rcases (show a ≠ 0 ∨ b ≠ 0 by
              by_contra hc; push_neg at hc; rw [hc.1, hc.2] at h; simp at h) with hz | hz
            · have := pow_pos (abs_pos.mpr hz) 2; rw [sq_abs] at this; nlinarith [sq_nonneg b]
            · have := pow_pos (abs_pos.mpr hz) 2; rw [sq_abs] at this; nlinarith [sq_nonneg a]
          omega)
        refine Relation.ReflTransGen.head (step1_of (a, b) (c, d) (by unfold torusOmega; simpa using hω)) ?_
        exact ih c d (prim_of a b c d hω) (by push_cast at hle; omega)


theorem prim2 (x y c d : ℤ) (h : x * d - y * c = 1) : Int.gcd x y = 1 := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  exact ⟨d, -c, by linear_combination h⟩

theorem st2 (α β γ : ℤ × ℤ) (h : torusOmega α β = 1)
    (hγ : γ = (α.1 + 2 * β.1, α.2 + 2 * β.2)) : TorusDehnStep 2 α γ := by
  rw [hγ]; exact step2_of α β h

abbrev T3 : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (1, 1)}

theorem part2 : ∀ α : ℤ × ℤ, Int.gcd α.1 α.2 = 1 →
    ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)),
      Relation.ReflTransGen (TorusDehnStep 2) α γ := by
  suffices H : ∀ n : ℕ, ∀ a b : ℤ, Int.gcd a b = 1 → a ^ 2 + b ^ 2 ≤ n →
      ∃ γ ∈ T3, Relation.ReflTransGen (TorusDehnStep 2) (a, b) γ by
    intro α h
    exact H (α.1 ^ 2 + α.2 ^ 2).toNat α.1 α.2 h (Int.self_le_toNat _)
  have s1 : TorusDehnStep 2 ((-1 : ℤ), (0 : ℤ)) (1, -2) := st2 _ (1, -1) _ (by decide) (by decide)
  have s2 : TorusDehnStep 2 ((1 : ℤ), (-2 : ℤ)) (1, 0) := st2 _ (0, 1) _ (by decide) (by decide)
  have s3 : TorusDehnStep 2 ((0 : ℤ), (-1 : ℤ)) (2, 1) := st2 _ (1, 1) _ (by decide) (by decide)
  have s4 : TorusDehnStep 2 ((2 : ℤ), (1 : ℤ)) (0, 1) := st2 _ (-1, 0) _ (by decide) (by decide)
  have s5 : TorusDehnStep 2 ((1 : ℤ), (-1 : ℤ)) (1, 1) := st2 _ (0, 1) _ (by decide) (by decide)
  have s6 : TorusDehnStep 2 ((-1 : ℤ), (-1 : ℤ)) (1, -1) := st2 _ (1, 0) _ (by decide) (by decide)
  have s7 : TorusDehnStep 2 ((-1 : ℤ), (1 : ℤ)) (-1, -1) := st2 _ (0, -1) _ (by decide) (by decide)
  have m10 : ((1 : ℤ), (0 : ℤ)) ∈ T3 := by decide
  have m01 : ((0 : ℤ), (1 : ℤ)) ∈ T3 := by decide
  have m11 : ((1 : ℤ), (1 : ℤ)) ∈ T3 := by decide
  have b1 : ∃ γ ∈ T3, Relation.ReflTransGen (TorusDehnStep 2) ((-1 : ℤ), (0 : ℤ)) γ :=
    ⟨_, m10, Relation.ReflTransGen.head s1 (Relation.ReflTransGen.single s2)⟩
  have b2 : ∃ γ ∈ T3, Relation.ReflTransGen (TorusDehnStep 2) ((0 : ℤ), (-1 : ℤ)) γ :=
    ⟨_, m01, Relation.ReflTransGen.head s3 (Relation.ReflTransGen.single s4)⟩
  have b3 : ∃ γ ∈ T3, Relation.ReflTransGen (TorusDehnStep 2) ((1 : ℤ), (-1 : ℤ)) γ :=
    ⟨_, m11, Relation.ReflTransGen.single s5⟩
  have b4 : ∃ γ ∈ T3, Relation.ReflTransGen (TorusDehnStep 2) ((-1 : ℤ), (-1 : ℤ)) γ :=
    ⟨_, m11, Relation.ReflTransGen.head s6 (Relation.ReflTransGen.single s5)⟩
  have b5 : ∃ γ ∈ T3, Relation.ReflTransGen (TorusDehnStep 2) ((-1 : ℤ), (1 : ℤ)) γ :=
    ⟨_, m11, Relation.ReflTransGen.head s7
      (Relation.ReflTransGen.head s6 (Relation.ReflTransGen.single s5))⟩
  have b6 : ∃ γ ∈ T3, Relation.ReflTransGen (TorusDehnStep 2) ((1 : ℤ), (0 : ℤ)) γ :=
    ⟨_, m10, Relation.ReflTransGen.refl⟩
  have b7 : ∃ γ ∈ T3, Relation.ReflTransGen (TorusDehnStep 2) ((0 : ℤ), (1 : ℤ)) γ :=
    ⟨_, m01, Relation.ReflTransGen.refl⟩
  have b8 : ∃ γ ∈ T3, Relation.ReflTransGen (TorusDehnStep 2) ((1 : ℤ), (1 : ℤ)) γ :=
    ⟨_, m11, Relation.ReflTransGen.refl⟩
  intro n
  induction n with
  | zero =>
    intro a b h hle
    push_cast at hle
    have ha2 : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have ha : a = 0 := by simpa using ha2
    have hb : b = 0 := by simpa using hb2
    subst ha hb
    simp at h
  | succ n ih =>
    intro a b h hle
    by_cases hs : a ^ 2 + b ^ 2 ≤ n
    · exact ih a b h hs
    · by_cases h4 : a ^ 2 + b ^ 2 ≤ 4
      · have ha1 : -2 ≤ a := by nlinarith [sq_nonneg b]
        have ha2 : a ≤ 2 := by nlinarith [sq_nonneg b]
        have hb1 : -2 ≤ b := by nlinarith [sq_nonneg a]
        have hb2 : b ≤ 2 := by nlinarith [sq_nonneg a]
        interval_cases a <;> interval_cases b <;> (try norm_num at h4) <;> (try norm_num at h) <;>
          first | exact b1 | exact b2 | exact b3 | exact b4 | exact b5 | exact b6 | exact b7 | exact b8
      · obtain ⟨c, d, hω, hlt⟩ := desc2 a b h (by omega)
        obtain ⟨γ, hγ, hr⟩ := ih (a + 2 * c) (b + 2 * d)
          (prim2 (a + 2 * c) (b + 2 * d) c d (by linear_combination hω))
          (by push_cast at hle; omega)
        exact ⟨γ, hγ, Relation.ReflTransGen.head
          (st2 (a, b) (c, d) _ (by unfold torusOmega; simpa using hω) rfl) hr⟩

theorem inv2 (α γ : ℤ × ℤ) (h : Relation.ReflTransGen (TorusDehnStep 2) α γ) :
    ((γ.1 : ZMod 2), (γ.2 : ZMod 2)) = ((α.1 : ZMod 2), (α.2 : ZMod 2)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    obtain ⟨β, _, hc⟩ := hst
    rw [hc]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, h2, zero_mul, add_zero]
    exact ih

theorem part3 : ∀ S : Finset (ℤ × ℤ),
      (∀ α : ℤ × ℤ, Int.gcd α.1 α.2 = 1 →
        ∃ γ ∈ S, Relation.ReflTransGen (TorusDehnStep 2) α γ) →
      3 ≤ S.card := by
  intro S hS
  obtain ⟨g1, hg1, r1⟩ := hS ((1 : ℤ), (0 : ℤ)) (by decide)
  obtain ⟨g2, hg2, r2⟩ := hS ((0 : ℤ), (1 : ℤ)) (by decide)
  obtain ⟨g3, hg3, r3⟩ := hS ((1 : ℤ), (1 : ℤ)) (by decide)
  have i1 := inv2 _ _ r1
  have i2 := inv2 _ _ r2
  have i3 := inv2 _ _ r3
  have h12 : g1 ≠ g2 := by
    intro e; rw [e, i2] at i1; revert i1; decide
  have h13 : g1 ≠ g3 := by
    intro e; rw [e, i3] at i1; revert i1; decide
  have h23 : g2 ≠ g3 := by
    intro e; rw [e, i3] at i2; revert i2; decide
  have hsub : ({g1, g2, g3} : Finset (ℤ × ℤ)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc : ({g1, g2, g3} : Finset (ℤ × ℤ)).card = 3 :=
    Finset.card_eq_three.mpr ⟨g1, g2, g3, h12, h13, h23, rfl⟩
  rw [← hc]
  exact Finset.card_le_card hsub

theorem part4 : ∀ (g : Nat) (S : Finset (Fin g → Int × Int)),
      (∀ α : Fin g → Int × Int, IsPrimitiveH1 g α →
        ∃ γ ∈ S, Relation.ReflTransGen (GenusDehnSqStep g) α γ) →
      2 ^ (2 * g) - 1 ≤ S.card := by
  intro g S hS
  classical
  have h2 : (2 : ZMod 2) = 0 := by decide
  let red : (Fin g → ℤ × ℤ) → (Fin g → ZMod 2 × ZMod 2) :=
    fun α i => (((α i).1 : ZMod 2), ((α i).2 : ZMod 2))
  have hinv : ∀ α γ, Relation.ReflTransGen (GenusDehnSqStep g) α γ → red γ = red α := by
    intro α γ h
    induction h with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨β, _, hc⟩ := hst
      rw [← ih]
      funext i
      simp only [red, hc i, Int.cast_add, Int.cast_mul, Int.cast_ofNat, h2, zero_mul, add_zero]
  let lift : (Fin g → ZMod 2 × ZMod 2) → (Fin g → ℤ × ℤ) :=
    fun m i => ((((m i).1.val : ℕ) : ℤ), (((m i).2.val : ℕ) : ℤ))
  have hrl : ∀ m, red (lift m) = m := by
    intro m
    funext i
    simp only [red, lift, Int.cast_natCast, ZMod.natCast_zmod_val]
  have z1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hprim : ∀ m, m ≠ 0 → IsPrimitiveH1 g (lift m) := by
    intro m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    by_cases h1 : (m i).1 = 0
    · have h2' : (m i).2 = 1 := z1 _ (fun e => hi (Prod.ext h1 e))
      refine ⟨fun j => if j = i then ((-1 : ℤ), (0 : ℤ)) else (0, 0), ?_⟩
      unfold genusOmega
      rw [Finset.sum_eq_single i]
      · simp [lift, h2']
        rfl
      · intro j _ hj
        simp [hj]
      · intro hh; exact absurd (Finset.mem_univ i) hh
    · have h1' : (m i).1 = 1 := z1 _ h1
      refine ⟨fun j => if j = i then ((0 : ℤ), (1 : ℤ)) else (0, 0), ?_⟩
      unfold genusOmega
      rw [Finset.sum_eq_single i]
      · simp [lift, h1']
        rfl
      · intro j _ hj
        simp [hj]
      · intro hh; exact absurd (Finset.mem_univ i) hh
  have hle : (Finset.univ.filter (fun m : Fin g → ZMod 2 × ZMod 2 => m ≠ 0)).card ≤ S.card := by
    calc (Finset.univ.filter (fun m : Fin g → ZMod 2 × ZMod 2 => m ≠ 0)).card
        ≤ (S.image red).card := by
          apply Finset.card_le_card
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          obtain ⟨γ, hγS, hγ⟩ := hS (lift m) (hprim m hm)
          exact Finset.mem_image.mpr ⟨γ, hγS, (hinv _ _ hγ).trans (hrl m)⟩
      _ ≤ S.card := Finset.card_image_le
  have hc : (Finset.univ.filter (fun m : Fin g → ZMod 2 × ZMod 2 => m ≠ 0)).card
      = 2 ^ (2 * g) - 1 := by
    rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    simp [Fintype.card_fun, Fintype.card_prod, ZMod.card, pow_mul]
  omega

end W20d

theorem OMA.solution : type_of% @OMA.S_mo_325529.main :=
  ⟨W20d.part1, W20d.part2, W20d.part3, W20d.part4⟩
