import OMAStatements.S_mo_234220_c2
import Mathlib

namespace BorelImage
open Matrix

variable {R : Type} [CommRing R] [IsLocalRing R]

/-- `H` contains the matrix `(a b; 0 d)`. -/
def Q (H : Subgroup (GL (Fin 2) R)) (a b d : R) : Prop := ∃ M ∈ H, M.val = !![a, b; 0, d]

variable {H : Subgroup (GL (Fin 2) R)}

lemma Q.mul {a b d a' b' d' : R} (h : Q H a b d) (h' : Q H a' b' d') :
    Q H (a * a') (a * b' + b * d') (d * d') := by
  obtain ⟨M, hM, e⟩ := h
  obtain ⟨N, hN, e'⟩ := h'
  refine ⟨M * N, H.mul_mem hM hN, ?_⟩
  rw [Units.val_mul, e, e']
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma Q.congr {a b d a' b' d' : R} (h : Q H a b d) (h1 : a = a') (h2 : b = b') (h3 : d = d') :
    Q H a' b' d' := by subst h1 h2 h3; exact h

lemma Q.units {a b d : R} (h : Q H a b d) : IsUnit a ∧ IsUnit d := by
  obtain ⟨M, hM, e⟩ := h
  have := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
  rw [e, Matrix.det_fin_two_of, mul_zero, sub_zero] at this
  exact ⟨isUnit_of_mul_isUnit_left this, isUnit_of_mul_isUnit_right this⟩

lemma Q.inv {a b d : R} (h : Q H a b d) :
    ∃ a' d', a * a' = 1 ∧ d * d' = 1 ∧ Q H a' (-(a' * b * d')) d' := by
  obtain ⟨⟨a, rfl⟩, ⟨d, rfl⟩⟩ := h.units
  obtain ⟨M, hM, e⟩ := h
  refine ⟨(a⁻¹ : Rˣ), (d⁻¹ : Rˣ), by simp, by simp, M⁻¹, H.inv_mem hM, ?_⟩
  have key : M.val * !![((a⁻¹ : Rˣ) : R), -((a⁻¹ : Rˣ) * b * (d⁻¹ : Rˣ)); 0, ((d⁻¹ : Rˣ) : R)] = 1 := by
    have ha : (a : R) * (a⁻¹ : Rˣ) = 1 := by simp
    have hd : (d : R) * (d⁻¹ : Rˣ) = 1 := by simp
    rw [e]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(b * (d⁻¹ : Rˣ))) * ha
  calc (M⁻¹).val = (M⁻¹).val * (M.val * _) := by rw [key, mul_one]
    _ = _ := by rw [← mul_assoc, ← Units.val_mul]; simp

variable (h2 : IsUnit (2 : R)) (hm : Q H (-1) 0 1)

include h2 hm in
/-- The structure of a subgroup of the Borel group that contains `diag(-1, 1)` and every `(a *; 0 1)`. -/
lemma structure_thm (hs : ∀ a : Rˣ, ∃ b, Q H a b 1) :
    ∃ I : Ideal R, (∀ b, b ∈ I ↔ Q H 1 b 1) ∧ (∀ a b d, Q H a b d → b ∈ I) ∧
      ∀ a b d, IsUnit a → b ∈ I → (∃ a' b', Q H a' b' d) → Q H a b d := by
  obtain ⟨t, ht⟩ := h2
  have ht' : (2 : R) * (t⁻¹ : Rˣ) = 1 := by rw [← ht]; simp
  have hadd : ∀ x y, Q H 1 x 1 → Q H 1 y 1 → Q H 1 (x + y) 1 := fun x y hx hy =>
    (hx.mul hy).congr (by ring) (by ring) (by ring)
  have hneg : ∀ x, Q H 1 x 1 → Q H 1 (-x) 1 := fun x hx =>
    ((hm.mul hx).mul hm).congr (by ring) (by ring) (by ring)
  have hone : Q H 1 0 1 := (hm.mul hm).congr (by ring) (by ring) (by ring)
  -- doubling
  have hdbl : ∀ a b d, Q H a b d → ∃ d', d * d' = 1 ∧ Q H 1 (2 * b * d') 1 := by
    intro a b d h
    obtain ⟨a', d', ha, hd, h'⟩ := h.inv
    refine ⟨d', hd, (h.mul ((hm.mul h').mul hm)).congr ?_ ?_ ?_⟩
    · linear_combination ha
    · linear_combination (b * d') * ha
    · linear_combination hd
  have hunit0 : ∀ (a : Rˣ) (b : R), Q H a b 1 → ∀ x, Q H 1 x 1 → Q H 1 (a * x) 1 := by
    intro a b h x hx
    obtain ⟨a', d', ha, hd, h'⟩ := h.inv
    have hd1 : d' = 1 := by simpa using hd
    subst hd1
    refine ((h.mul hx).mul h').congr ?_ ?_ ?_
    · linear_combination ha
    · linear_combination (-b) * ha
    · ring
  have hunit : ∀ (a : Rˣ) x, Q H 1 x 1 → Q H 1 (a * x) 1 := fun a x hx => by
    obtain ⟨b, hb⟩ := hs a
    exact hunit0 a b hb x hx
  let I : Ideal R :=
    { carrier := {b | Q H 1 b 1}
      add_mem' := fun {x y} hx hy => hadd x y hx hy
      zero_mem' := hone
      smul_mem' := by
        intro r x hx
        rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with ⟨v, hv⟩ | ⟨v, hv⟩
        · simpa [← hv] using hunit v x hx
        · have := hadd _ _ hx (hneg _ (hunit v x hx))
          refine this.congr rfl ?_ rfl
          rw [hv, smul_eq_mul]; ring }
  have hI : ∀ b, b ∈ I ↔ Q H 1 b 1 := fun b => Iff.rfl
  have hoff : ∀ a b d, Q H a b d → b ∈ I := by
    intro a b d h
    obtain ⟨d', hd, h'⟩ := hdbl a b d h
    have := I.mul_mem_left (d * (t⁻¹ : Rˣ)) ((hI _).2 h')
    convert this using 1
    linear_combination (-(b * (2 * (t⁻¹ : Rˣ)))) * hd - b * ht'
  refine ⟨I, hI, hoff, ?_⟩
  rintro a b d ⟨a, rfl⟩ hb ⟨a', b', h⟩
  obtain ⟨⟨α, rfl⟩, ⟨δ, rfl⟩⟩ := h.units
  have hb' := hoff _ _ _ h
  -- diag(α, δ)
  have h0 : Q H 1 (-(b' * (δ⁻¹ : Rˣ))) 1 := (hI _).1 (I.neg_mem (I.mul_mem_right _ hb'))
  have h1 : Q H α 0 δ := (h0.mul h).congr (by ring) (by
    have : ((δ⁻¹ : Rˣ) : R) * δ = 1 := by simp
    linear_combination (-b') * this) (by ring)
  obtain ⟨c, hc⟩ := hs (a * α⁻¹)
  have h2' : Q H 1 (-c) 1 := (hI _).1 (I.neg_mem (hoff _ _ _ hc))
  have h3 : Q H ((a * α⁻¹ : Rˣ) : R) 0 1 := (h2'.mul hc).congr (by ring) (by ring) (by ring)
  have h4 : Q H 1 (b * (δ⁻¹ : Rˣ)) 1 := (hI _).1 (I.mul_mem_right _ hb)
  refine ((h4.mul h3).mul h1).congr (by simp) ?_ (by ring)
  have : ((δ⁻¹ : Rˣ) : R) * δ = 1 := by simp
  linear_combination b * this

end BorelImage

open Matrix BorelImage in
theorem OMA.solution : type_of% @OMA.S_mo_234220_c2.main := by
  intro l hl hl2 G _ ρ hlow hsurj
  have h2 : IsUnit (2 : ℤ_[l]) := by
    have hc : (l : ℕ).Coprime 2 := (Nat.coprime_primes hl.out Nat.prime_two).2 hl2
    have := (PadicInt.isUnit_iff (p := l) (z := (2 : ℤ_[l]))).2 (by
      have h := (PadicInt.norm_natCast_eq_one_iff (p := l) (n := 2)).2 hc
      simpa using h)
    exact this
  obtain ⟨t, ht⟩ := h2
  obtain ⟨g0, hg0, hg0'⟩ := hsurj (-1)
  set b0 := (ρ g0).val 0 1 with hb0
  set c : ℤ_[l] := -(b0 * (t⁻¹ : ℤ_[l]ˣ)) with hc
  have ht' : (2 : ℤ_[l]) * (t⁻¹ : ℤ_[l]ˣ) = 1 := by rw [← ht]; simp
  let u : GL (Fin 2) ℤ_[l] :=
    ⟨!![1, c; 0, 1], !![1, -c; 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have huv : u.val = !![1, c; 0, 1] := rfl
  have hui : (u⁻¹).val = !![1, -c; 0, 1] := rfl
  let H : Subgroup (GL (Fin 2) ℤ_[l]) := ((MulAut.conj u).toMonoidHom.comp ρ).range
  have hH : ∀ M, M ∈ H ↔ ∃ g, M = u * ρ g * u⁻¹ := by
    intro M
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩
  have hform : ∀ g, (u * ρ g * u⁻¹).val =
      !![(ρ g).val 0 0, (ρ g).val 0 1 + c * (ρ g).val 1 1 - c * (ρ g).val 0 0; 0, (ρ g).val 1 1] := by
    intro g
    have h10 := hlow g
    have he : (ρ g).val = !![(ρ g).val 0 0, (ρ g).val 0 1; 0, (ρ g).val 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h10]
    rw [Units.val_mul, Units.val_mul, huv, hui, he]
    generalize (ρ g).val 0 0 = x, (ρ g).val 0 1 = y, (ρ g).val 1 1 = z
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hQ : ∀ g, Q H ((ρ g).val 0 0) ((ρ g).val 0 1 + c * (ρ g).val 1 1 - c * (ρ g).val 0 0)
      ((ρ g).val 1 1) := fun g => ⟨_, (hH _).2 ⟨g, rfl⟩, hform g⟩
  have hm : Q H (-1) 0 1 := by
    refine (hQ g0).congr (by simpa using hg0) ?_ hg0'
    rw [hg0, hg0', ← hb0, hc]
    push_cast
    linear_combination (-b0) * ht'
  have hs : ∀ a : ℤ_[l]ˣ, ∃ b, Q H (a : ℤ_[l]) b 1 := by
    intro a
    obtain ⟨g, h1, h2⟩ := hsurj a
    exact ⟨_, (hQ g).congr h1 rfl h2⟩
  obtain ⟨I, hI, hoff, hall⟩ := structure_thm ⟨t, ht⟩ hm hs
  have himg : ∀ M : GL (Fin 2) ℤ_[l], (∃ g, M = u * ρ g * u⁻¹) ↔
        M.val 1 0 = 0 ∧ (∃ g, M.val 1 1 = (ρ g).val 1 1) ∧ M.val 0 1 ∈ I := by
    intro M
    constructor
    · rintro ⟨g, rfl⟩
      rw [hform g]
      exact ⟨rfl, ⟨g, rfl⟩, hoff _ _ _ (hQ g)⟩
    · rintro ⟨h10, ⟨g, hg⟩, hb⟩
      have hMe : M.val = !![M.val 0 0, M.val 0 1; 0, M.val 1 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h10]
      have hu : IsUnit (M.val 0 0) := by
        have := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
        rw [hMe, Matrix.det_fin_two_of, mul_zero, sub_zero] at this
        exact isUnit_of_mul_isUnit_left this
      obtain ⟨N, hN, hNe⟩ := hall (M.val 0 0) (M.val 0 1) (M.val 1 1) hu hb
        ⟨_, _, (hQ g).congr rfl rfl hg.symm⟩
      have : N = M := Units.ext (hNe.trans hMe.symm)
      exact (hH M).1 (this ▸ hN)
  refine ⟨u, c, I, huv, himg, ?_, ?_⟩
  · by_cases h : I = ⊥
    · exact Or.inl h
    · exact Or.inr (PadicInt.ideal_eq_span_pow_p h)
  · have hconj : ∀ g h, ρ g * ρ h = ρ h * ρ g ↔
        (u * ρ g * u⁻¹) * (u * ρ h * u⁻¹) = (u * ρ h * u⁻¹) * (u * ρ g * u⁻¹) := by
      intro g h
      rw [show (u * ρ g * u⁻¹) * (u * ρ h * u⁻¹) = u * (ρ g * ρ h) * u⁻¹ by group,
        show (u * ρ h * u⁻¹) * (u * ρ g * u⁻¹) = u * (ρ h * ρ g) * u⁻¹ by group]
      simp
    constructor
    · intro h g g'
      rw [hconj]
      have e := hoff _ _ _ (hQ g)
      have e' := hoff _ _ _ (hQ g')
      rw [h, Ideal.mem_bot] at e e'
      apply Units.ext
      rw [Units.val_mul (u * ρ g * u⁻¹) (u * ρ g' * u⁻¹),
        Units.val_mul (u * ρ g' * u⁻¹) (u * ρ g * u⁻¹), hform g, hform g', e, e']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · intro h
      rw [eq_bot_iff]
      intro b hb
      obtain ⟨M, hM, hMe⟩ := (hI b).1 hb
      obtain ⟨N, hN, hNe⟩ := hm
      obtain ⟨g, rfl⟩ := (hH M).1 hM
      obtain ⟨g', rfl⟩ := (hH N).1 hN
      have := congrArg (fun X : GL (Fin 2) ℤ_[l] => X.val 0 1) ((hconj g g').1 (h g g'))
      beta_reduce at this
      rw [Units.val_mul (u * ρ g * u⁻¹) (u * ρ g' * u⁻¹),
        Units.val_mul (u * ρ g' * u⁻¹) (u * ρ g * u⁻¹), hMe, hNe] at this
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this
      rw [Ideal.mem_bot]
      have h2b : 2 * b = 0 := by linear_combination this
      calc b = (2 * (t⁻¹ : ℤ_[l]ˣ)) * b := by rw [ht', one_mul]
        _ = 0 := by linear_combination ((t⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * h2b
