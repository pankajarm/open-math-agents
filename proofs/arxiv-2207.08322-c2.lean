import OMAStatements.S_arxiv_2207_08322_c2
import Mathlib

/-! Proof: the involution (x, y) ↦ (x, -y) has the points with y = 0 as fixed points, and the
roots other than a given root r are paired by x ↦ -r - x (no fixed point since the discriminant
is nonzero). -/

namespace Par2207

lemma invol_parity {α : Type} [Fintype α] [DecidableEq α] (f : α → α) (hf : ∀ x, f (f x) = x)
    [Fintype (Function.fixedPoints f)] :
    Fintype.card α ≡ Fintype.card (Function.fixedPoints f) [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let g : Function.End α := f
  have h : g ^ 2 ^ 1 = 1 := by
    rw [pow_one, sq]
    show (fun x => f (f x)) = (fun x => x)
    funext x; exact hf x
  have := Equiv.Perm.card_fixedPoints_modEq (f := g) (p := 2) (n := 1) h
  convert this

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- points ≡ roots (mod 2). -/
lemma points_roots (c d : F) (h2 : (2 : F) ≠ 0) :
    Fintype.card {q : F × F // q.2 ^ 2 = q.1 ^ 3 + c * q.1 + d} ≡
      Fintype.card {x : F // x ^ 3 + c * x + d = 0} [MOD 2] := by
  classical
  let σ : {q : F × F // q.2 ^ 2 = q.1 ^ 3 + c * q.1 + d} →
      {q : F × F // q.2 ^ 2 = q.1 ^ 3 + c * q.1 + d} :=
    fun q => ⟨(q.1.1, -q.1.2), by simpa [neg_sq] using q.2⟩
  have hσ : ∀ q, σ (σ q) = q := by
    intro q; apply Subtype.ext; simp [σ]
  have h1 := invol_parity σ hσ
  have hfix : ∀ q : {q : F × F // q.2 ^ 2 = q.1 ^ 3 + c * q.1 + d},
      q ∈ Function.fixedPoints σ ↔ q.1.2 = 0 := by
    intro q
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, σ]
    constructor
    · intro h
      have : -q.1.2 = q.1.2 := by
        have := congrArg (fun z => z.1.2) h; simpa using this
      have h3 : (2 : F) * q.1.2 = 0 := by linear_combination -this
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h h2
      · exact h
    · intro h; apply Subtype.ext; ext <;> simp [h]
  have e : Function.fixedPoints σ ≃ {x : F // x ^ 3 + c * x + d = 0} :=
    { toFun := fun q => ⟨q.1.1.1, by
        have h0 := (hfix q.1).1 q.2
        have := q.1.2
        rw [h0] at this
        linear_combination -this⟩
      invFun := fun x => ⟨⟨(x.1, 0), by simpa using x.2.symm⟩, (hfix _).2 rfl⟩
      left_inv := by
        intro q
        apply Subtype.ext; apply Subtype.ext
        have h0 := (hfix q.1).1 q.2
        ext
        · rfl
        · exact h0.symm
      right_inv := by intro x; rfl }
  rw [Fintype.card_congr e] at h1
  exact h1

/-- With a root `r` and nonzero discriminant, the number of roots is odd. -/
lemma roots_odd (c d r : F) (_h2 : (2 : F) ≠ 0) (hΔ : 4 * c ^ 3 + 27 * d ^ 2 ≠ 0)
    (hr : r ^ 3 + c * r + d = 0) :
    Odd (Fintype.card {x : F // x ^ 3 + c * x + d = 0}) := by
  classical
  have hd : d = -(r ^ 3 + c * r) := by linear_combination hr
  have hΔ' : (3 * r ^ 2 + c) ^ 2 * (3 * r ^ 2 + 4 * c) ≠ 0 := by
    intro h; apply hΔ; rw [hd]; linear_combination h
  have hA : 3 * r ^ 2 + c ≠ 0 := by
    intro h; apply hΔ'; rw [h]; ring
  have hB : 3 * r ^ 2 + 4 * c ≠ 0 := by
    intro h; apply hΔ'; rw [h]; ring
  have hiff : ∀ x : F, x ^ 3 + c * x + d = 0 ↔ x = r ∨ x ^ 2 + r * x + (r ^ 2 + c) = 0 := by
    intro x
    have : x ^ 3 + c * x + d = (x - r) * (x ^ 2 + r * x + (r ^ 2 + c)) := by
      rw [hd]; ring
    rw [this, mul_eq_zero, sub_eq_zero]
  have e1 : {x : F // x ^ 3 + c * x + d = 0} ≃
      {x : F // x = r ∨ x ^ 2 + r * x + (r ^ 2 + c) = 0} :=
    Equiv.subtypeEquivRight hiff
  rw [Fintype.card_congr e1, Fintype.card_subtype_or_disjoint]
  · rw [Fintype.card_subtype_eq]
    -- the quadratic's roots are paired
    let τ : {x : F // x ^ 2 + r * x + (r ^ 2 + c) = 0} → {x : F // x ^ 2 + r * x + (r ^ 2 + c) = 0} :=
      fun x => ⟨-r - x.1, by linear_combination x.2⟩
    have hτ : ∀ x, τ (τ x) = x := by intro x; apply Subtype.ext; simp [τ]
    have hnf : ∀ x, x ∉ Function.fixedPoints τ := by
      intro x hx
      have h' : -r - x.1 = x.1 := congrArg Subtype.val hx
      apply hB
      linear_combination 4 * x.2 + (2 * x.1 + r) * h'
    have hp := invol_parity τ hτ
    have h0 : Fintype.card (Function.fixedPoints τ) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun x => hnf x.1 x.2⟩
    rw [h0] at hp
    have : Even (Fintype.card {x : F // x ^ 2 + r * x + (r ^ 2 + c) = 0}) :=
      Nat.even_iff.2 hp
    rw [add_comm]; exact this.add_one
  · intro P hP hQ x hx
    have h1 : x = r := hP x hx
    have h3 : x ^ 2 + r * x + (r ^ 2 + c) = 0 := hQ x hx
    rw [h1] at h3
    exact hA (by linear_combination h3)

end Par2207

open OMA.S_arxiv_2207_08322_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08322_c2.main := by
  intro A B p hp hp2 hdisc
  have : Fact p.Prime := ⟨hp⟩
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hΔ : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 ≠ 0 := by
    intro h; apply hdisc
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  have key := Par2207.points_roots (A : ZMod p) (B : ZMod p) h2
  have hap : Even (ap A B p) ↔ Odd (Fintype.card {x : ZMod p // x ^ 3 + (A : ZMod p) * x + (B : ZMod p) = 0}) := by
    unfold ap affCount
    rw [Nat.card_eq_fintype_card, Int.even_sub]
    have hpe : ¬ Even p := Nat.not_even_iff_odd.2 hodd
    have hk : Even (Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 + (A : ZMod p) * q.1 + (B : ZMod p)}) ↔
        Even (Fintype.card {x : ZMod p // x ^ 3 + (A : ZMod p) * x + (B : ZMod p) = 0}) := by
      rw [Nat.even_iff, Nat.even_iff]; exact Iff.of_eq (congrArg (· = 0) key)
    simp only [Int.even_coe_nat]
    rw [← Nat.not_even_iff_odd]
    tauto
  have part1 : Even (ap A B p) ↔ ∃ x : ZMod p, x ^ 3 + (A : ZMod p) * x + (B : ZMod p) = 0 := by
    rw [hap]
    constructor
    · intro h
      obtain ⟨x⟩ := Fintype.card_pos_iff.1 h.pos
      exact ⟨x.1, x.2⟩
    · rintro ⟨x, hx⟩
      exact Par2207.roots_odd _ _ x h2 hΔ hx
  refine ⟨part1, ?_⟩
  rintro ⟨r, hr⟩
  have hev : Even (ap A B p) := part1.2 ⟨(r : ZMod p), by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) hr⟩
  refine ⟨hev, fun hpr => ?_⟩
  exact (hpr.even_iff).1 (Int.natAbs_even.2 hev)
