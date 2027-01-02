import OMAStatements.S_mo_101332_c2
import Mathlib

namespace Aux101332

/-- The fibre is a coset of the prime field. -/
theorem coset (p : ℕ) (k : Type) [Field k] [CharP k p] [IsAlgClosed k] (hp : p.Prime)
    (n : ℕ) (a : k) : ∃ y₀ : k, y₀ ^ p - y₀ = a ^ n ∧
      OMA.S_mo_101332_c2.fibre p n a
        = Set.range fun j : ZMod p => y₀ + (ZMod.castHom dvd_rfl k) j := by
  have : Fact p.Prime := ⟨hp⟩
  have hdeg : (Polynomial.X ^ p - Polynomial.X - Polynomial.C (a ^ n) : Polynomial k).degree
      = (p : WithBot ℕ) := by
    have h1 : (Polynomial.X ^ p - Polynomial.X - Polynomial.C (a ^ n) : Polynomial k)
        = Polynomial.X ^ p - (Polynomial.X + Polynomial.C (a ^ n)) := by ring
    rw [h1, Polynomial.degree_sub_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_add_C, Polynomial.degree_X_pow]
    exact_mod_cast hp.one_lt
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ p - Polynomial.X - Polynomial.C (a ^ n) : Polynomial k)
    (by rw [hdeg]; exact_mod_cast hp.ne_zero)
  have hy₀' : y₀ ^ p - y₀ = a ^ n := by
    have h := hy₀
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h
    exact h
  refine ⟨y₀, hy₀', ?_⟩
  ext y
  simp only [OMA.S_mo_101332_c2.fibre, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hy
    have hd : (y - y₀) ^ p = y - y₀ := by
      rw [sub_pow_char]
      have h : y ^ p - y = y₀ ^ p - y₀ := by rw [hy, hy₀']
      linear_combination h
    have hmem : (y - y₀) ∈ (⊥ : Subfield k) :=
      (Subfield.mem_bot_iff_pow_eq_self k p).2 hd
    rw [← ZMod.fieldRange_castHom_eq_bot p, RingHom.mem_fieldRange] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, by rw [hj]; ring⟩
  · rintro ⟨j, rfl⟩
    have hj : ((ZMod.castHom dvd_rfl k) j) ^ p = (ZMod.castHom dvd_rfl k) j := by
      rw [← map_pow, ZMod.pow_card]
    rw [add_pow_char, hj]
    linear_combination hy₀'

end Aux101332

theorem OMA.solution : type_of% @OMA.S_mo_101332_c2.main := by
  intro p k _ _ _ hp
  have hfact : Fact p.Prime := ⟨hp⟩
  refine ⟨Aux101332.coset p k hp, ?_, ?_, ?_⟩
  · intro n a
    obtain ⟨y₀, _, hset⟩ := Aux101332.coset p k hp n a
    rw [hset, Set.ncard_range_of_injective]
    · simp
    · intro i j hij
      have h : (ZMod.castHom dvd_rfl k) i = (ZMod.castHom dvd_rfl k) j := by
        simpa using hij
      exact (ZMod.castHom (dvd_rfl (a := p)) k).injective h
  · rintro rfl n a y
    simp only [OMA.S_mo_101332_c2.fibre, Set.mem_ofPred_eq, CharTwo.sub_eq_add]
  · intro hp2 n hn
    have h2 : (2 : k) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : k) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff k p] at h'
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')
    have h21 : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-((2 : k)⁻¹ * (2 : k)⁻¹)) hn
    refine ⟨a, ?_⟩
    have hset : OMA.S_mo_101332_c2.fibre 2 n a = {(2 : k)⁻¹} := by
      ext y
      simp only [OMA.S_mo_101332_c2.fibre, Set.mem_ofPred_eq, Set.mem_singleton_iff, ha]
      constructor
      · intro hy
        have hsq : (y - (2 : k)⁻¹) ^ 2 = 0 := by linear_combination hy - y * h21
        have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
        exact sub_eq_zero.1 h0
      · rintro rfl
        linear_combination (2 : k)⁻¹ * h21
    rw [hset, Set.ncard_singleton]
