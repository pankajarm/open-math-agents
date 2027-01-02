import OMAStatements.S_arxiv_2509_22390_c2

private lemma square {G R : Type} [Group G] (pi : G → R) (dual : R → R) (d : ℕ)
    (hi : ∀ z w, pi z = pi w ↔ z^d = w^d) (hd : ∀ z, dual (pi z) = pi (z⁻¹))
    (z : G) (hz : dual (pi z) = pi z) : (z^d)^2 = 1 := by
  have he := (hi z (z⁻¹)).mp (hz.symm.trans (hd z))
  rw [inv_pow] at he
  rw [pow_two]
  exact (congrArg (fun g => z^d * g) he).trans (mul_inv_cancel _)

private lemma reduction {G : Type} [Group G] {z : G} (hsq : z^2 = 1)
    (k : ℕ) : z^k = z^(k%2) := by
  calc
    z^k = z^(k%2 + 2*(k/2)) := by rw [Nat.mod_add_div]
    _ = z^(k%2) := by rw [pow_add, pow_mul, hsq, one_pow, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_22390_c2.main := by
  intro G R T _ N d rank a pi dual gamma _ _ hi hd hg z w hz hw
  have sz := square pi dual d hi hd z hz
  have sw := square pi dual d hi hd w hw
  constructor
  · intro equal
    by_cases he : pi z = pi w
    · exact Or.inl he
    right
    intro t hl hu
    by_contra h
    have ho : a t % 2 = 1 := by omega
    have ht := equal t hl hu
    rw [hg z t hl hu, hg w t hl hu, mul_right_cancel_iff, pow_mul z, pow_mul w,
      reduction sz, reduction sw, ho, pow_one, pow_one] at ht
    exact he ((hi z w).mpr ht)
  · rintro (he|ha) t hl hu
    · rw [he]
    · rw [hg z t hl hu, hg w t hl hu, pow_mul z, pow_mul w, reduction sz,
        reduction sw, ha t hl hu, pow_zero, pow_zero]
