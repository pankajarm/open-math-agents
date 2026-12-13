import OMAStatements.S_mo_181857
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators

namespace X209w3B

open OMA.S_mo_181857 Polynomial

noncomputable abbrev Pq {R : Type} [CommRing R] (n : ℕ) (s : R) : R[X] := X ^ n - C s

noncomputable def phi {R : Type} [CommRing R] (n : ℕ) (s : R) (f : Fin n → R) :
    AdjoinRoot (Pq n s) :=
  ∑ k : Fin n, AdjoinRoot.of (Pq n s) (f k) * AdjoinRoot.root (Pq n s) ^ (k : ℕ)

theorem phi_eq_mk {R : Type} [CommRing R] (n : ℕ) (s : R) (f : Fin n → R) :
    phi n s f = AdjoinRoot.mk (Pq n s) (∑ k : Fin n, C (f k) * X ^ (k : ℕ)) := by
  simp [phi, map_sum, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

theorem coeff_sum_fin {R : Type} [CommRing R] (n : ℕ) (f : Fin n → R) (j : Fin n) :
    (∑ k : Fin n, C (f k) * X ^ (k : ℕ)).coeff j = f j := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h.symm)
  · simp

theorem phi_inj {R : Type} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (s : R) (f g : Fin n → R)
    (h : phi n s f = phi n s g) : f = g := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · funext k; exact Subsingleton.elim _ _
  have hmon : (Pq n s).Monic := monic_X_pow_sub_C s (by omega)
  have hdeg : (Pq n s).degree = n := degree_X_pow_sub_C (by omega) s
  rw [phi_eq_mk, phi_eq_mk, AdjoinRoot.mk_eq_mk] at h
  rw [← Finset.sum_sub_distrib] at h
  have e : ∑ k : Fin n, (C (f k) * X ^ (k : ℕ) - C (g k) * X ^ (k : ℕ)) =
      ∑ k : Fin n, C ((f - g) k) * X ^ (k : ℕ) := by
    apply Finset.sum_congr rfl; intro k _; simp [sub_mul]
  rw [e] at h
  have hlt := degree_sum_fin_lt (f - g)
  have h0 : (∑ k : Fin n, C ((f - g) k) * X ^ (k : ℕ)) = 0 := by
    rw [← (modByMonic_eq_zero_iff_dvd hmon).2 h]
    symm
    rw [modByMonic_eq_self_iff hmon, hdeg]
    exact hlt
  funext j
  have := coeff_sum_fin n (f - g) j
  rw [h0, coeff_zero] at this
  have := this.symm
  simpa [sub_eq_zero] using this

theorem root_pow_n {R : Type} [CommRing R] (n : ℕ) (s : R) :
    AdjoinRoot.root (Pq n s) ^ n = AdjoinRoot.of (Pq n s) s := by
  have h := AdjoinRoot.mk_self (f := Pq n s)
  rw [Pq, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact h

theorem inner_sum {R : Type} [CommRing R] (n : ℕ) (s : R) (a b : Fin n) (x : R) :
    ∑ k : Fin n, AdjoinRoot.of (Pq n s)
        (if a.1 + b.1 = k.1 then x else if a.1 + b.1 = k.1 + n then s * x else 0) *
        AdjoinRoot.root (Pq n s) ^ (k : ℕ) =
      AdjoinRoot.of (Pq n s) x * AdjoinRoot.root (Pq n s) ^ (a.1 + b.1) := by
  have ha := a.2
  have hb := b.2
  by_cases hab : a.1 + b.1 < n
  · rw [Finset.sum_eq_single ⟨a.1 + b.1, hab⟩]
    · simp
    · intro k _ hk
      rw [if_neg, if_neg, map_zero, zero_mul]
      · omega
      · intro h; apply hk; ext; simp [h]
    · simp
  · rw [Finset.sum_eq_single ⟨a.1 + b.1 - n, by omega⟩]
    · simp only
      rw [if_neg (by omega), if_pos (by omega), map_mul, ← root_pow_n]
      have e : a.1 + b.1 = n + (a.1 + b.1 - n) := by omega
      conv_rhs => rw [e, pow_add]
      ring
    · intro k _ hk
      rw [if_neg, if_neg, map_zero, zero_mul]
      · intro h; apply hk; ext; simp; omega
      · omega
    · simp

theorem phi_mul {R : Type} [CommRing R] (n : ℕ) (s : R) (f g : Fin n → R) :
    phi n s (mulCyclic n s f g) = phi n s f * phi n s g := by
  unfold phi mulCyclic
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [inner_sum n s a b (f a * g b), map_mul, pow_add]
  ring


theorem phi_one {R : Type} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (s : R) :
    phi n s (oneCyclic n) = 1 := by
  unfold phi oneCyclic
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro k _ hk
    rw [if_neg, map_zero, zero_mul]
    intro h; apply hk; ext; simp [h]
  · simp

theorem phi_gen {R : Type} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (s : R) :
    phi n s (genCyclic n) = AdjoinRoot.root (Pq n s) := by
  unfold phi genCyclic
  rw [Finset.sum_eq_single ⟨1, by omega⟩]
  · simp
  · intro k _ hk
    rw [if_neg, map_zero, zero_mul]
    intro h; apply hk; ext; simp [h]
  · simp

theorem phi_smul {R : Type} [CommRing R] (n : ℕ) (s c : R) (f : Fin n → R) :
    phi n s (smulCyclic c f) = AdjoinRoot.of (Pq n s) c * phi n s f := by
  unfold phi smulCyclic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [map_mul]; ring

theorem phi_pow {R : Type} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (s : R) (m : ℕ) :
    phi n s (powCyclic n s (genCyclic n) m) = AdjoinRoot.root (Pq n s) ^ m := by
  induction m with
  | zero => simp [powCyclic, phi_one n (by omega)]
  | succ m ih => rw [powCyclic, phi_mul, ih, phi_gen n hn, pow_succ]

theorem part1 {R : Type} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (s : R) :
      (∀ f g, mulCyclic n s f g = mulCyclic n s g f) ∧
      (∀ f, mulCyclic n s (oneCyclic n) f = f) ∧
      (∀ f g h, mulCyclic n s (mulCyclic n s f g) h = mulCyclic n s f (mulCyclic n s g h)) ∧
      powCyclic n s (genCyclic n) n = smulCyclic s (oneCyclic n) := by
  have hi := phi_inj n (by omega) s
  refine ⟨fun f g => hi _ _ ?_, fun f => hi _ _ ?_, fun f g h => hi _ _ ?_, hi _ _ ?_⟩
  · rw [phi_mul, phi_mul, mul_comm]
  · rw [phi_mul, phi_one n (by omega), one_mul]
  · rw [phi_mul, phi_mul, phi_mul, phi_mul, mul_assoc]
  · rw [phi_pow n hn, phi_smul, phi_one n (by omega), mul_one, root_pow_n]

theorem scale_hom {R : Type} [CommRing R] (n : ℕ) (s₁ s₂ μ : R) (h : s₁ = μ ^ n * s₂) :
    IsCyclicAlgHom n s₁ s₂ (scaleCyclic μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    simp only [scaleCyclic, oneCyclic]
    split_ifs with hk
    · rw [hk]; ring
    · ring
  · intro f g; funext k; simp only [scaleCyclic, addCyclic]; ring
  · intro r f; funext k; simp only [scaleCyclic, smulCyclic]; ring
  · intro f g; funext k
    simp only [scaleCyclic, mulCyclic, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    split_ifs with h1 h2
    · rw [← h1, pow_add]; ring
    · have e : μ ^ a.1 * μ ^ b.1 = μ ^ k.1 * μ ^ n := by rw [← pow_add, ← pow_add, h2]
      rw [h]
      linear_combination (-(s₂ * f a * g b)) * e
    · ring


theorem mul_single_zero {R : Type} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (s' : R) (F G : Fin n → R)
    (a0 b0 : Fin n) (hab : a0.1 + b0.1 = n) (hF : ∀ a, a ≠ a0 → F a = 0) (hG : ∀ b, b ≠ b0 → G b = 0) :
    mulCyclic n s' F G ⟨0, by omega⟩ = s' * (F a0 * G b0) := by
  unfold mulCyclic
  rw [Finset.sum_eq_single a0]
  · rw [Finset.sum_eq_single b0]
    · simp only
      rw [if_neg (by have := a0.2; have := b0.2; omega), if_pos (by simp [hab])]
    · intro b _ hb
      simp [hG b hb]
    · simp
  · intro a _ ha
    simp [hF a ha]
  · simp

theorem part4 {R : Type} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (s lam μ : R)
    (hs : ∀ x : R, x * s = 0 → x = 0)
    (hm : ∀ f g, scaleCyclic μ (mulCyclic n (lam * s) f g) =
        mulCyclic n s (scaleCyclic μ f) (scaleCyclic μ g)) : μ ^ n = lam := by
  let e1 : Fin n → R := fun k => if k.1 = 1 then 1 else 0
  let e2 : Fin n → R := fun k => if k.1 = n - 1 then 1 else 0
  have h := congrFun (hm e1 e2) ⟨0, by omega⟩
  have a0b0 : (1 : ℕ) + (n - 1) = n := by omega
  have L := mul_single_zero n (by omega) (lam * s) e1 e2 ⟨1, by omega⟩ ⟨n - 1, by omega⟩ a0b0
    (by intro a ha; simp only [e1]; rw [if_neg]; intro h'; apply ha; ext; exact h')
    (by intro b hb; simp only [e2]; rw [if_neg]; intro h'; apply hb; ext; exact h')
  have Rr := mul_single_zero n (by omega) s (scaleCyclic μ e1) (scaleCyclic μ e2)
    ⟨1, by omega⟩ ⟨n - 1, by omega⟩ a0b0
    (by intro a ha; simp only [e1, scaleCyclic]; rw [if_neg, mul_zero]; intro h'; apply ha; ext; exact h')
    (by intro b hb; simp only [e2, scaleCyclic]; rw [if_neg, mul_zero]; intro h'; apply hb; ext; exact h')
  simp only [scaleCyclic] at h
  rw [L, Rr] at h
  simp only [e1, e2, scaleCyclic, if_true, pow_zero, one_mul, mul_one] at h
  have h3 : (μ ^ n - lam) * s = 0 := by
    have : μ ^ 1 * μ ^ (n - 1) = μ ^ n := by rw [← pow_add, a0b0]
    linear_combination (-1 : R) * h - s * this
  have := hs _ h3
  linear_combination this

theorem part5a : ¬ ∃ Φ : (Fin 2 → ℤ) → (Fin 2 → ℤ), IsCyclicAlgHom 2 (-1) 1 Φ := by
  rintro ⟨Φ, h1, h2, h3, h4⟩
  have eg : mulCyclic 2 (-1) (genCyclic 2) (genCyclic 2) = smulCyclic (-1) (oneCyclic 2) := by
    funext k
    fin_cases k <;> simp [mulCyclic, genCyclic, smulCyclic, oneCyclic, Fin.sum_univ_two]
  have := h4 (genCyclic 2) (genCyclic 2)
  rw [eg, h3, h1] at this
  have h0 := congrFun this 0
  simp [mulCyclic, smulCyclic, oneCyclic, Fin.sum_univ_two] at h0
  nlinarith [sq_nonneg (Φ (genCyclic 2) 0), sq_nonneg (Φ (genCyclic 2) 1)]


theorem scale_comp {R : Type} [CommRing R] (n : ℕ) (a b : R) (f : Fin n → R) :
    scaleCyclic b (scaleCyclic a f) = scaleCyclic (a * b) f := by
  funext k; simp only [scaleCyclic]; ring

theorem all_parts :
    (∀ {R : Type} [CommRing R] (n : ℕ), 2 ≤ n → ∀ (s : R),
      (∀ f g, mulCyclic n s f g = mulCyclic n s g f) ∧
      (∀ f, mulCyclic n s (oneCyclic n) f = f) ∧
      (∀ f g h, mulCyclic n s (mulCyclic n s f g) h = mulCyclic n s f (mulCyclic n s g h)) ∧
      powCyclic n s (genCyclic n) n = smulCyclic s (oneCyclic n)) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ) (s₁ s₂ s₃ g₁₂ g₂₃ : R),
      s₁ = g₁₂ ^ n * s₂ → s₂ = g₂₃ ^ n * s₃ →
      IsCyclicAlgHom n s₁ s₂ (scaleCyclic g₁₂) ∧
      IsCyclicAlgHom n s₂ s₃ (scaleCyclic g₂₃) ∧
      IsCyclicAlgHom n s₁ s₃ (scaleCyclic (g₁₂ * g₂₃)) ∧
      (∀ f : Fin n → R, scaleCyclic g₂₃ (scaleCyclic g₁₂ f) = scaleCyclic (g₁₂ * g₂₃) f)) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ) (s lam μ μInv : R),
      μ * μInv = 1 → μ ^ n = lam →
      IsCyclicAlgHom n (lam * s) s (scaleCyclic μ) ∧
      IsCyclicAlgHom n s (lam * s) (scaleCyclic μInv) ∧
      (∀ f : Fin n → R, scaleCyclic μInv (scaleCyclic μ f) = f) ∧
      (∀ f : Fin n → R, scaleCyclic μ (scaleCyclic μInv f) = f) ∧
      (∀ (g : R) (f : Fin n → R), scaleCyclic g (scaleCyclic μ f) = scaleCyclic μ (scaleCyclic g f)) ∧
      (∀ μ₂ μ₂Inv : R, μ₂ * μ₂Inv = 1 → μ₂ ^ n = lam →
        (∀ f : Fin n → R, scaleCyclic μ₂Inv (scaleCyclic μ f) = scaleCyclic (μ * μ₂Inv) f) ∧
        (μ * μ₂Inv) ^ n = 1)) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ), 2 ≤ n → ∀ (s lam μ : R),
      (∀ x : R, x * s = 0 → x = 0) →
      (∀ f g, scaleCyclic μ (mulCyclic n (lam * s) f g) =
        mulCyclic n s (scaleCyclic μ f) (scaleCyclic μ g)) →
      μ ^ n = lam) ∧
    ((¬ ∃ Φ : (Fin 2 → ℤ) → (Fin 2 → ℤ), IsCyclicAlgHom 2 (-1) 1 Φ) ∧
      (∀ {R : Type} [CommRing R] (s i : R), i * i = -1 →
        IsCyclicAlgHom 2 (-s) s (scaleCyclic i) ∧
        IsCyclicAlgHom 2 s (-s) (scaleCyclic (-i)) ∧
        (∀ f : Fin 2 → R, scaleCyclic (-i) (scaleCyclic i f) = f) ∧
        (∀ f : Fin 2 → R, scaleCyclic i (scaleCyclic (-i) f) = f))) := by
  refine ⟨fun n hn s => part1 n hn s, ?_, ?_, fun n hn s lam μ hs hm => part4 n hn s lam μ hs hm,
    part5a, ?_⟩
  · intro R _ n s₁ s₂ s₃ g₁₂ g₂₃ h1 h2
    refine ⟨scale_hom n s₁ s₂ g₁₂ h1, scale_hom n s₂ s₃ g₂₃ h2, scale_hom n s₁ s₃ _ ?_,
      fun f => scale_comp n _ _ f⟩
    rw [h1, h2]; ring
  · intro R _ n s lam μ μInv hinv hpow
    have hfix : ∀ f : Fin n → R, scaleCyclic 1 f = f := by
      intro f; funext k; simp [scaleCyclic]
    refine ⟨scale_hom n _ _ _ (by rw [hpow]), scale_hom n _ _ _ ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hpow, ← mul_assoc, ← mul_pow, mul_comm μInv, hinv, one_pow, one_mul]
    · intro f; rw [scale_comp, hinv, hfix]
    · intro f; rw [scale_comp, mul_comm, hinv, hfix]
    · intro g f; rw [scale_comp, scale_comp, mul_comm]
    · intro μ₂ μ₂Inv h2 hp2
      refine ⟨fun f => scale_comp n _ _ f, ?_⟩
      rw [mul_pow, hpow, ← hp2, ← mul_pow, h2, one_pow]
  · intro R _ s i hi
    have hfix : ∀ f : Fin 2 → R, scaleCyclic 1 f = f := by
      intro f; funext k; simp [scaleCyclic]
    refine ⟨scale_hom 2 _ _ _ ?_, scale_hom 2 _ _ _ ?_, ?_, ?_⟩
    · linear_combination (-s) * hi
    · linear_combination (s) * hi
    · intro f; rw [scale_comp, show i * -i = 1 by linear_combination (-1 : R) * hi, hfix]
    · intro f; rw [scale_comp, show -i * i = 1 by linear_combination (-1 : R) * hi, hfix]

end X209w3B

theorem OMA.solution : type_of% @OMA.S_mo_181857.main := X209w3B.all_parts
