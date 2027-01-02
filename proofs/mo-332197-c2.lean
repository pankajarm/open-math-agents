import OMAStatements.S_mo_332197_c2
import Mathlib

namespace P332197
open OMA.S_mo_332197_c2 Matrix

theorem mem_Zloc (p : ℕ) [Fact p.Prime] (x : ℚ) : x ∈ Zloc p ↔ ¬ p ∣ x.den := by
  simp [Zloc, Valuation.mem_valuationSubring_iff, Rat.padicValuation_le_one_iff]

noncomputable def phi (p : ℕ) [Fact p.Prime] : Zloc p →+* ℤ_[p] :=
  RingHom.codRestrict ((Rat.castHom ℚ_[p]).comp (Zloc p).subtype) (PadicInt.subring p)
    (fun x => Padic.norm_rat_le_one ((mem_Zloc p x.1).1 x.2))

theorem phi_coe (p : ℕ) [Fact p.Prime] (q : Zloc p) : ((phi p q : ℤ_[p]) : ℚ_[p]) = ((q : ℚ) : ℚ_[p]) := rfl

theorem phi_inj (p : ℕ) [Fact p.Prime] : Function.Injective (phi p) := by
  intro a b h
  have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h
  simp only [phi_coe] at this
  exact Subtype.ext (Rat.cast_injective this)

theorem iso_of_sq {R : Type} [CommRing R] (i : R) (hi : i * i = -1) : ConicIso (1 : Matrix (Fin 3) (Fin 3) R) (split R) := by
  have h : diagonal ![1, i, 1] * diagonal ![1, -i, 1] = (1 : Matrix (Fin 3) (Fin 3) R) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; fin_cases j <;> simp [hi]
  have h' : diagonal ![1, -i, 1] * diagonal ![1, i, 1] = (1 : Matrix (Fin 3) (Fin 3) R) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; fin_cases j <;> simp [hi]
  refine ⟨⟨_, _, h, h'⟩, 1, ?_⟩
  simp only [diagonal_transpose, mul_one, diagonal_mul_diagonal, split, Units.val_one, one_smul]
  congr 1; ext j; fin_cases j <;> simp [hi]

theorem res_sq {R : Type} [CommRing R] [IsLocalRing R] (p : ℕ) (hp : ¬ IsUnit (p : R)) (n : ℤ) (hn : (p : ℤ) ∣ n * n + 1) :
    (IsLocalRing.residue R n) * (IsLocalRing.residue R n) = -1 := by
  obtain ⟨k, hk⟩ := hn
  have h0 : IsLocalRing.residue R (p : R) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]; exact (IsLocalRing.mem_maximalIdeal _).2 hp
  have := congrArg (fun z : ℤ => IsLocalRing.residue R (z : R)) hk
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, map_add, map_mul, map_one, h0, zero_mul] at this
  exact eq_neg_of_add_eq_zero_left this

theorem split_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (split R).map f = split S := by
  unfold split
  rw [diagonal_map (map_zero f)]; congr 1; ext j; fin_cases j <;> simp

theorem one_map' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (1 : Matrix (Fin 3) (Fin 3) R).map f = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

theorem refl' {R : Type} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : ConicIso A A := ⟨1, 1, by simp⟩

def L1 {R : Type} [CommRing R] [IsLocalRing R] (p : ℕ) (hp : ¬ IsUnit (p : R)) (n : ℤ) (hn : (p : ℤ) ∣ n * n + 1) : Lift R where
  A := 1
  symm := by simp [IsSymm]
  smooth := by simp
  special := by rw [one_map']; exact iso_of_sq _ (res_sq p hp n hn)

def L2 (R : Type) [CommRing R] [IsLocalRing R] : Lift R where
  A := split R
  symm := by simp [IsSymm, split]
  smooth := by simp [split, det_diagonal, Fin.prod_univ_three]
  special := by rw [split_map]; exact refl' _

theorem not_iso (p : ℕ) [Fact p.Prime] : ¬ ConicIso (1 : Matrix (Fin 3) (Fin 3) (Zloc p)) (split (Zloc p)) := by
  rintro ⟨M, u, h⟩
  have h1 : (M.1 *ᵥ ![1, 1, 0]) ⬝ᵥ (M.1 *ᵥ ![1, 1, 0]) = 0 := by
    have : (M.1 *ᵥ ![1, 1, 0]) ⬝ᵥ (M.1 *ᵥ ![1, 1, 0]) = ![1, 1, 0] ⬝ᵥ ((M.1.transpose * 1 * M.1) *ᵥ ![1, 1, 0]) := by
      rw [mul_one, ← mulVec_mulVec, dotProduct_mulVec ![1, 1, 0], vecMul_transpose]
    rw [this, h]
    simp [split, smul_mulVec, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  have h2 : M.1 *ᵥ ![1, 1, 0] = 0 := by
    generalize M.1 *ᵥ ![1, 1, 0] = w at h1
    have h3 : ((w 0 : Zloc p) : ℚ) * w 0 + (w 1 : ℚ) * w 1 + (w 2 : ℚ) * w 2 = 0 := by
      have := congrArg (fun z : Zloc p => (z : ℚ)) h1
      simpa [dotProduct, Fin.sum_univ_three] using this
    ext j
    fin_cases j
    · show ((w 0 : Zloc p) : ℚ) = 0
      nlinarith [mul_self_nonneg (w 0 : ℚ), mul_self_nonneg (w 1 : ℚ), mul_self_nonneg (w 2 : ℚ)]
    · show ((w 1 : Zloc p) : ℚ) = 0
      nlinarith [mul_self_nonneg (w 0 : ℚ), mul_self_nonneg (w 1 : ℚ), mul_self_nonneg (w 2 : ℚ)]
    · show ((w 2 : Zloc p) : ℚ) = 0
      nlinarith [mul_self_nonneg (w 0 : ℚ), mul_self_nonneg (w 1 : ℚ), mul_self_nonneg (w 2 : ℚ)]
  have h4 : M⁻¹.1 *ᵥ (M.1 *ᵥ ![1, 1, 0]) = ![1, 1, 0] := by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]; simp
  rw [h2, mulVec_zero] at h4
  have := congrFun h4 0
  simp at this

theorem padic_sq (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (n : ℤ) (hn : (p : ℤ) ∣ n * n + 1) : ∃ i : ℤ_[p], i * i = -1 := by
  have hp : p.Prime := Fact.out
  have hcop : ¬ (p : ℤ) ∣ 2 * n := by
    intro h
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h with h | h
    · have : p ∣ 2 := by exact_mod_cast h
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
    · have : (p : ℤ) ∣ 1 := by
        have := dvd_sub hn (h.mul_left n); simpa using this
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  have hd : ‖((2 * n : ℤ) : ℤ_[p])‖ = 1 := by
    rcases lt_or_eq_of_le (PadicInt.norm_le_one ((2 * n : ℤ) : ℤ_[p])) with h | h
    · exact absurd (PadicInt.norm_int_lt_one_iff_dvd _ |>.1 h) hcop
    · exact h
  have hv : ‖((n * n + 1 : ℤ) : ℤ_[p])‖ < 1 := PadicInt.norm_int_lt_one_iff_dvd _ |>.2 hn
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := p) (R := ℤ) (F := (Polynomial.X ^ 2 + 1 : Polynomial ℤ)) (a := (n : ℤ_[p])) (by
    have e1 : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).aeval (n : ℤ_[p]) = ((n * n + 1 : ℤ) : ℤ_[p]) := by simp [sq]
    have e2 : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).derivative.aeval (n : ℤ_[p]) = ((2 * n : ℤ) : ℤ_[p]) := by
      simp
      exact Or.inl (map_ofNat _ 2)
    rw [e1, e2, hd]; simpa using hv)
  refine ⟨z, ?_⟩
  simp at hz
  linear_combination hz

end P332197

theorem OMA.solution : type_of% @OMA.S_mo_332197_c2.main := by
  intro p _ hp4
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
  have hn : (p : ℤ) ∣ n * n + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [← hy]; ring
  obtain ⟨i, hi⟩ := P332197.padic_sq p (by omega) n hn
  have hu2 : ¬ IsUnit ((p : ℕ) : ℤ_[p]) := PadicInt.p_nonunit
  have hu1 : ¬ IsUnit ((p : ℕ) : OMA.S_mo_332197_c2.Zloc p) := by
    intro h
    apply hu2
    have := h.map (P332197.phi p)
    simpa using this
  have key : OMA.S_mo_332197_c2.ConicIso ((P332197.L1 (R := OMA.S_mo_332197_c2.Zloc p) p hu1 n hn).A.map (P332197.phi p))
      ((P332197.L2 (OMA.S_mo_332197_c2.Zloc p)).A.map (P332197.phi p)) := by
    show OMA.S_mo_332197_c2.ConicIso ((1 : Matrix _ _ _).map _) ((OMA.S_mo_332197_c2.split _).map _)
    rw [P332197.one_map', P332197.split_map]
    exact P332197.iso_of_sq i hi
  refine ⟨P332197.phi p, P332197.phi_coe p, ⟨P332197.L1 p hu1 n hn, P332197.L2 _, P332197.not_iso p, key⟩, ?_⟩
  rintro O _ ⟨e₁, e₂, h1, h2, hnat⟩
  apply P332197.not_iso p
  apply (h1 (P332197.L1 p hu1 n hn) (P332197.L2 _)).1
  have a := hnat (P332197.L1 p hu1 n hn) (P332197.L1 p hu2 n hn) (P332197.one_map' _).symm
  have b := hnat (P332197.L2 _) (P332197.L2 _) (P332197.split_map _).symm
  have c : e₂ (P332197.L1 p hu2 n hn) = e₂ (P332197.L2 _) := (h2 _ _).2 (P332197.iso_of_sq i hi)
  rw [a, b] at c
  ext x
  have := congrArg (fun f : O →+* ℤ_[p] => f x) c
  exact congrArg _ (P332197.phi_inj p this)
