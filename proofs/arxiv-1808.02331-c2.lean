import OMAStatements.S_arxiv_1808_02331_c2
import Mathlib

namespace W24d
open OMA.S_arxiv_1808_02331_c2

section
variable {G : Type} [Group G] [Fintype G]

lemma grade_mul (b c : G → ℕ) : OMA.S_arxiv_1808_02331_c2.grade (mul b c) = OMA.S_arxiv_1808_02331_c2.grade b * OMA.S_arxiv_1808_02331_c2.grade c := by
  unfold OMA.S_arxiv_1808_02331_c2.grade mul
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ (fun _ => rfl)

lemma prime_not (a : G → ℕ) (hp : (OMA.S_arxiv_1808_02331_c2.grade a).Prime) : ¬ IsComposite a := by
  rintro ⟨b, c, hb, hc, rfl⟩
  rw [grade_mul] at hp
  rcases Nat.prime_mul_iff.1 hp with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

lemma mul_pos_of {b c : G → ℕ} {y z : G} (hb : 0 < b y) (hc : 0 < c z) : 0 < mul b c (y * z) := by
  unfold mul
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
  rw [inv_mul_cancel_left]
  exact Nat.mul_pos hb hc

omit [Group G] in
lemma exists_other {b : G → ℕ} {y : G} (hb : 2 ≤ OMA.S_arxiv_1808_02331_c2.grade b) (h1 : b y = 1) : ∃ y', y' ≠ y ∧ 0 < b y' := by
  classical
  by_contra! hc
  have : OMA.S_arxiv_1808_02331_c2.grade b = b y := by
    unfold OMA.S_arxiv_1808_02331_c2.grade
    rw [Finset.sum_eq_single y (fun z _ hz => Nat.le_zero.1 (hc z hz)) (by simp)]
  omega

lemma spike_not [DecidableEq G] (h : G) (n : ℕ) (hh : h ≠ 1) (_hn : 2 ≤ n) : ¬ IsComposite (spike n h) := by
  rintro ⟨b, c, hb, hc, he⟩
  have hsupp : ∀ x, 0 < mul b c x → x = 1 ∨ x = h := by
    intro x hx
    rw [← he] at hx
    unfold spike at hx
    by_cases h1 : x = 1
    · exact Or.inl h1
    by_cases h2 : x = h
    · exact Or.inr h2
    simp [h1, h2] at hx
  have h1 : mul b c 1 = 1 := by rw [← he]; simp [spike]
  -- the unique term at the identity
  have hsum : ∑ y, b y * c y⁻¹ = 1 := by
    have := h1; unfold mul at this; simpa using this
  obtain ⟨y0, hy0⟩ : ∃ y0, 0 < b y0 * c y0⁻¹ := by
    by_contra! hc'
    have : ∑ y, b y * c y⁻¹ = 0 := Finset.sum_eq_zero fun y _ => Nat.le_zero.1 (hc' y)
    omega
  have hle : b y0 * c y0⁻¹ ≤ 1 := hsum ▸ Finset.single_le_sum (f := fun y => b y * c y⁻¹)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ y0)
  have hone : b y0 * c y0⁻¹ = 1 := by omega
  have hb0 : b y0 = 1 := Nat.eq_one_of_mul_eq_one_right hone
  have hc0 : c y0⁻¹ = 1 := Nat.eq_one_of_mul_eq_one_left hone
  have hother : ∀ y, y ≠ y0 → b y * c y⁻¹ = 0 := by
    intro y hy
    classical
    have := Finset.add_le_sum (f := fun y => b y * c y⁻¹) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ y0) (Finset.mem_univ y) (Ne.symm hy)
    rw [hsum, hone] at this
    omega
  obtain ⟨y1, hy1, hby1⟩ := exists_other hb hb0
  obtain ⟨z1, hz1, hcz1⟩ := exists_other hc hc0
  have e1 : y1 * y0⁻¹ = h := by
    rcases hsupp _ (mul_pos_of hby1 (show 0 < c y0⁻¹ by omega)) with h' | h'
    · exact absurd (mul_inv_eq_one.1 h') hy1
    · exact h'
  have e2 : y0 * z1 = h := by
    rcases hsupp _ (mul_pos_of (show 0 < b y0 by omega) hcz1) with h' | h'
    · exact absurd (eq_inv_of_mul_eq_one_right h') hz1
    · exact h'
  have e3 := hsupp _ (mul_pos_of hby1 hcz1)
  have hy1' : y1 = h * y0 := by rw [← e1, inv_mul_cancel_right]
  have hz1' : z1 = y0⁻¹ * h := by rw [← e2, inv_mul_cancel_left]
  rw [hy1', hz1', mul_assoc, mul_inv_cancel_left] at e3
  rcases e3 with e3 | e3
  · have : y1⁻¹ = z1 := by
      rw [hy1', hz1', mul_inv_rev, (inv_eq_of_mul_eq_one_left e3)]
    have := hother y1 hy1
    rw [‹y1⁻¹ = z1›] at this
    exact absurd this (Nat.mul_pos hby1 hcz1).ne'
  · exact hh (by simpa using e3)

lemma grade_spike [DecidableEq G] (h : G) (n : ℕ) (hh : h ≠ 1) (hn : 2 ≤ n) : OMA.S_arxiv_1808_02331_c2.grade (spike n h) = n := by
  unfold OMA.S_arxiv_1808_02331_c2.grade spike
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : G)), if_pos rfl,
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hh, Finset.mem_univ h⟩), if_neg hh, if_pos rfl,
    Finset.sum_eq_zero]
  · omega
  · intro x hx
    simp only [Finset.mem_erase] at hx
    simp [hx.1, hx.2.1]

end

/-! ### The group of order two -/

lemma sum_C2 {M : Type} [AddCommMonoid M] (f : C2 → M) : ∑ x, f x = f 1 + f gen := by
  rw [← (Fintype.sum_equiv Multiplicative.ofAdd (fun x : ZMod 2 => f (Multiplicative.ofAdd x)) f (fun _ => rfl))]
  exact Fin.sum_univ_two _

def chi (x : C2) : ℤ := if x = 1 then 1 else -1

lemma chi_mul : ∀ x y : C2, chi (x * y) = chi x * chi y := by decide

lemma chi_gen : chi gen = -1 := by decide

lemma psi_eq (a : C2 → ℕ) : psi a = ∑ x, chi x * a x := by
  rw [sum_C2, chi_gen, psi]; simp [chi]; ring

lemma psi_mul (b c : C2 → ℕ) : psi (mul b c) = psi b * psi c := by
  rw [psi_eq, psi_eq, psi_eq]
  unfold mul
  calc ∑ x, chi x * ((∑ y, b y * c (y⁻¹ * x) : ℕ) : ℤ)
      = ∑ y, ∑ x, chi x * ((b y : ℤ) * c (y⁻¹ * x)) := by
        simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ y, ∑ z, chi (y * z) * ((b y : ℤ) * c z) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        exact (Fintype.sum_equiv (Equiv.mulLeft y) (fun z => chi (y * z) * ((b y : ℤ) * c z)) _
          (fun z => by simp)).symm
    _ = ∑ y, (chi y * b y) * ∑ z, chi z * c z := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [chi_mul]; ring
    _ = _ := by rw [Finset.sum_mul]

lemma grade_C2 (a : C2 → ℕ) : OMA.S_arxiv_1808_02331_c2.grade a = a 1 + a gen := sum_C2 a

lemma psi_inj (a b : C2 → ℕ) (hg : OMA.S_arxiv_1808_02331_c2.grade a = OMA.S_arxiv_1808_02331_c2.grade b) (hp : psi a = psi b) : a = b := by
  rw [grade_C2, grade_C2] at hg
  unfold psi at hp
  have h1 : a 1 = b 1 := by omega
  have h2 : a gen = b gen := by omega
  funext x
  have : ∀ x : C2, x = 1 ∨ x = gen := by decide
  rcases this x with rfl | rfl
  · exact h1
  · exact h2

lemma psi_bound (a : C2 → ℕ) : |psi a| ≤ OMA.S_arxiv_1808_02331_c2.grade a ∧ Even (psi a + OMA.S_arxiv_1808_02331_c2.grade a) := by
  rw [grade_C2]; unfold psi
  refine ⟨abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩, ⟨a 1, by push_cast; ring⟩⟩

lemma realize (d : ℕ) (x : ℤ) (hx : |x| ≤ d) (he : Even (x + d)) : ∃ b : C2 → ℕ, OMA.S_arxiv_1808_02331_c2.grade b = d ∧ psi b = x := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  refine ⟨fun z => if z = 1 then k.toNat else (k - x).toNat, ?_, ?_⟩
  · rw [grade_C2]
    rw [if_pos rfl, if_neg (show gen ≠ 1 by decide)]
    omega
  · unfold psi
    dsimp only
    rw [if_pos rfl, if_neg (show gen ≠ 1 by decide)]
    omega

lemma comp_iff (n : ℕ) (a : C2 → ℕ) (hn : 2 ≤ n) (ha : OMA.S_arxiv_1808_02331_c2.grade a = n) :
    IsComposite a ↔ ∃ d ∈ n.divisors, 1 < d ∧ d < n ∧ ∃ x y : ℤ, |x| ≤ d ∧ |y| ≤ (n / d : ℕ) ∧
        Even (x + d) ∧ Even (y + (n / d : ℕ)) ∧ psi a = x * y := by
  constructor
  · rintro ⟨b, c, hb, hc, rfl⟩
    rw [grade_mul] at ha
    have hd : n / OMA.S_arxiv_1808_02331_c2.grade b = OMA.S_arxiv_1808_02331_c2.grade c := by
      rw [← ha, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨OMA.S_arxiv_1808_02331_c2.grade b, Nat.mem_divisors.2 ⟨⟨OMA.S_arxiv_1808_02331_c2.grade c, ha.symm⟩, by omega⟩, by omega, ?_, psi b, psi c, ?_⟩
    · rw [← ha]; nlinarith
    · rw [hd]
      exact ⟨(psi_bound b).1, (psi_bound c).1, (psi_bound b).2, (psi_bound c).2, psi_mul b c⟩
  · rintro ⟨d, hd, h1, h2, x, y, hx, hy, hex, hey, hp⟩
    obtain ⟨b, hb, hpb⟩ := realize d x hx hex
    obtain ⟨c, hc, hpc⟩ := realize _ y hy hey
    have hdn := Nat.div_mul_cancel (Nat.mem_divisors.1 hd).1
    have hq : 2 ≤ n / d := by
      by_contra hq
      interval_cases h : n / d <;> omega
    refine ⟨b, c, by omega, by omega, psi_inj _ _ ?_ ?_⟩
    · rw [grade_mul, hb, hc, ha, mul_comm, hdn]
    · rw [psi_mul, hpb, hpc, hp]

end W24d

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_02331_c2.main :=
  ⟨fun _ _ _ a hp => W24d.prime_not a hp,
   fun _ _ _ _ h n hh hn => ⟨W24d.grade_spike h n hh hn, W24d.spike_not h n hh hn⟩,
   W24d.psi_inj, W24d.comp_iff⟩
