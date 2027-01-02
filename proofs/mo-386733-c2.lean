import OMAStatements.S_mo_386733_c2
import Mathlib

/-! Flatness is torsion-freeness over k[t]; the singular points come from multiplying the i-th partial derivative by x_i. -/

namespace ToricSmoothing
open MvPolynomial OMA.S_mo_386733_c2

variable {k : Type} [Field k] {d : ℕ}

lemma fib_eq (c : k) : fib k d c = X 0 ^ d - ∏ i : Fin d, X i.succ + C c * ∑ i, X i ^ d := by
  simp [fib, fam, map_sum, map_prod]

lemma ev (c : k) (x : Fin (d + 1) → k) :
    eval x (fib k d c) = x 0 ^ d - ∏ i : Fin d, x i.succ + c * ∑ i, x i ^ d := by
  simp [fib_eq, eval_sum, eval_prod]

lemma pd_prod (l : Fin (d + 1)) (s : Finset (Fin d)) (h : ∀ j ∈ s, j.succ ≠ l) :
    pderiv l (∏ j ∈ s, X j.succ : MvPolynomial (Fin (d + 1)) k) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, pderiv_mul, ih fun j hj => h j (by simp [hj]), pderiv_X_of_ne (h a (by simp))]
    simp

lemma pd_sum (i : Fin (d + 1)) :
    pderiv i (∑ j, X j ^ d : MvPolynomial (Fin (d + 1)) k) = (d : MvPolynomial (Fin (d + 1)) k) * X i ^ (d - 1) := by
  rw [map_sum, Finset.sum_eq_single i]
  · simp [pderiv_pow]
  · intro j _ hj; simp [pderiv_pow, pderiv_X_of_ne hj]
  · simp

lemma pd_zero (c : k) (x : Fin (d + 1) → k) :
    eval x (pderiv 0 (fib k d c)) = (1 + c) * (d * x 0 ^ (d - 1)) := by
  have h : pderiv 0 (∏ i : Fin d, X i.succ : MvPolynomial (Fin (d + 1)) k) = 0 :=
    pd_prod _ _ fun j _ => Fin.succ_ne_zero j
  rw [fib_eq, map_add, map_sub, h, pderiv_C_mul, pd_sum]
  simp [pderiv_pow]; ring

lemma pd_succ (c : k) (x : Fin (d + 1) → k) (i : Fin d) :
    eval x (pderiv i.succ (fib k d c)) =
      - ∏ j ∈ Finset.univ.erase i, x j.succ + c * (d * x i.succ ^ (d - 1)) := by
  have h : pderiv i.succ (∏ i : Fin d, X i.succ : MvPolynomial (Fin (d + 1)) k) =
      ∏ j ∈ Finset.univ.erase i, X j.succ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), pderiv_mul, pd_prod i.succ (Finset.univ.erase i)
      fun j hj => by simpa using hj]
    simp
  have h0 : pderiv i.succ (X 0 ^ d : MvPolynomial (Fin (d + 1)) k) = 0 := by
    rw [pderiv_pow, pderiv_X_of_ne (Fin.succ_ne_zero i).symm, mul_zero]
  rw [fib_eq, map_add, map_sub, h, h0, pderiv_C_mul, pd_sum]
  simp [eval_prod]

/-! flatness -/

lemma noC (hd : 3 ≤ d) (p : Polynomial k) (hp : Prime p) : ¬ C p ∣ fam k d := by
  rintro ⟨q, hq⟩
  have key : ∀ x : Fin (d + 1) → Polynomial k, p ∣ eval x (fam k d) := fun x =>
    ⟨eval x q, by rw [hq]; simp⟩
  have h1 := key (Fin.cons 1 0)
  have h2 := key (Fin.cons 0 (Pi.single ⟨0, by omega⟩ 1))
  have hd0 : d ≠ 0 := by omega
  have p1 : ∏ i : Fin d, (0 : Fin d → Polynomial k) i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin d)) rfl
  have p2 : ∏ i : Fin d, (Pi.single ⟨0, by omega⟩ 1 : Fin d → Polynomial k) i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨1, by omega⟩ : Fin d)) (by simp)
  simp only [Pi.single_apply] at p2
  simp [fam, eval_sum, eval_prod, Fin.sum_univ_succ, hd0] at h1
  simp [fam, eval_sum, eval_prod, Fin.sum_univ_succ, hd0, p2, Pi.single_apply, ite_pow] at h2
  exact hp.not_isUnit (isUnit_of_dvd_one ((dvd_add_left h2).1 h1))

lemma cancelC (hd : 3 ≤ d) (a : Polynomial k) (ha : a ≠ 0) :
    ∀ u : MvPolynomial (Fin (d + 1)) (Polynomial k), fam k d ∣ C a * u → fam k d ∣ u := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ a h => intro u hu; exact ((h.map C).dvd_mul_left).1 hu
  | h₃ a p ha0 hp ih =>
    rintro u ⟨v, hv⟩
    rw [C_mul, mul_assoc] at hv
    have hp' : Prime (C p : MvPolynomial (Fin (d + 1)) (Polynomial k)) := (prime_C_iff _).2 hp
    rcases hp'.dvd_or_dvd (Dvd.intro _ hv) with h | ⟨w, hw⟩
    · exact (noC hd p hp h).elim
    · refine ih ha0 u ⟨w, mul_left_cancel₀ hp'.ne_zero ?_⟩
      rw [hv, hw]; ring

lemma flat (hd : 3 ≤ d) :
    Module.Flat (Polynomial k) (MvPolynomial (Fin (d + 1)) (Polynomial k) ⧸ Ideal.span {fam k d}) := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  rintro x hx
  obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff _).1 hx
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : Ideal.Quotient.mk (Ideal.span {fam k d}) (C a * u) = 0 := by
    rw [← MvPolynomial.smul_eq_C_mul]; exact hax
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  exact (Submodule.mem_bot _).2 (Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mem_span_singleton.2 (cancelC hd a (nonZeroDivisors.ne_zero ha) u h)))

lemma homog : (fam k d).IsHomogeneous d := by
  have h : (∏ i : Fin d, X i.succ : MvPolynomial (Fin (d + 1)) (Polynomial k)).IsHomogeneous d := by
    simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin d)) (fun i => (X i.succ : MvPolynomial (Fin (d + 1)) (Polynomial k)))
      (fun _ => 1) fun i _ => isHomogeneous_X _ _
  have h0 : ∀ i : Fin (d + 1), (X i ^ d : MvPolynomial (Fin (d + 1)) (Polynomial k)).IsHomogeneous d := fun i => by
    simpa using (isHomogeneous_X (Polynomial k) i).pow d
  refine ((h0 0).sub h).add ?_
  exact IsHomogeneous.C_mul (IsHomogeneous.sum _ _ _ fun i _ => h0 i) _

/-! the toric fibre -/

lemma toric [IsAlgClosed k] (hd : 3 ≤ d) : {x | eval x (fib k d 0) = 0} =
      Set.range fun u : Fin d → k => (Fin.cons (∏ i, u i) fun i => u i ^ d : Fin (d + 1) → k) := by
  ext x
  simp only [Set.mem_ofPred_eq, ev, zero_mul, add_zero, sub_eq_zero, Set.mem_range]
  constructor
  · intro hx
    choose u hu using fun i : Fin d => IsAlgClosed.exists_pow_nat_eq (x i.succ) (by omega : 0 < d)
    have hz : (∏ i, u i) ^ d = x 0 ^ d := by rw [← Finset.prod_pow, hx]; simp [hu]
    let i₀ : Fin d := ⟨0, by omega⟩
    by_cases h0 : x 0 = 0
    · refine ⟨u, ?_⟩
      rw [h0, zero_pow (by omega)] at hz
      refine funext fun i => Fin.cases ?_ (fun i => ?_) i
      · simpa [h0] using eq_zero_of_pow_eq_zero hz
      · simp [hu]
    · have hp : (∏ i, u i) ≠ 0 := fun h => by
        rw [h, zero_pow (by omega)] at hz; exact h0 (eq_zero_of_pow_eq_zero hz.symm)
      have hr : (x 0 / ∏ i, u i) ^ d = 1 := by rw [div_pow, hz, div_self (pow_ne_zero _ h0)]
      refine ⟨fun i => (Pi.mulSingle i₀ (x 0 / ∏ i, u i) : Fin d → k) i * u i, ?_⟩
      refine funext fun i => Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle', Finset.mem_univ, if_true]
        field_simp
      · simp only [Fin.cons_succ, mul_pow, hu]
        by_cases hi : i = i₀
        · subst hi; simp [hr]
        · simp [Pi.mulSingle_eq_of_ne hi]
  · rintro ⟨u, rfl⟩
    simp [Finset.prod_pow]

lemma sing0 [CharZero k] (hd : 3 ≤ d) (x : Fin (d + 1) → k) : IsSing (fib k d 0) x ↔
      x ≠ 0 ∧ x 0 = 0 ∧ ∃ i j : Fin d, i ≠ j ∧ x i.succ = 0 ∧ x j.succ = 0 := by
  have hdk : (d : k) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  refine and_congr_right fun _ => ⟨fun ⟨_, h⟩ => ?_, fun ⟨h0, i, j, hij, hi, hj⟩ => ⟨?_, fun l => ?_⟩⟩
  · have h0 : x 0 = 0 := by
      have := h 0
      rw [pd_zero] at this
      simpa [hdk, show d - 1 ≠ 0 by omega] using this
    have h1 : ∀ i : Fin d, ∃ j : Fin d, j ≠ i ∧ x j.succ = 0 := fun i => by
      have := h i.succ
      rw [pd_succ] at this
      simpa [Finset.prod_eq_zero_iff] using this
    obtain ⟨j, -, hj⟩ := h1 ⟨0, by omega⟩
    obtain ⟨i, hi, hi'⟩ := h1 j
    exact ⟨h0, i, j, hi, hi', hj⟩
  · rw [ev, h0, Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_pow (by omega)]; simp
  · refine Fin.cases ?_ (fun l => ?_) l
    · rw [pd_zero, h0, zero_pow (by omega)]; simp
    · rw [pd_succ]
      have : ∃ m ∈ Finset.univ.erase l, x (Fin.succ m) = 0 := by
        by_cases hl : i = l
        · exact ⟨j, by simp [← hl, hij.symm], hj⟩
        · exact ⟨i, by simp [hl], hi⟩
      rw [Finset.prod_eq_zero_iff.2 this]; simp

lemma smooth [CharZero k] (hd : 3 ≤ d) (c : k) (h0 : c ≠ 0) (h1 : c ≠ -1) (h2 : ((d : k) * c) ^ d ≠ 1) :
    ¬ ∃ x, IsSing (fib k d c) x := by
  have hdk : (d : k) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rintro ⟨x, hx, -, h⟩
  have hx0 : x 0 = 0 := by
    have := h 0
    rw [pd_zero] at this
    have h3 : 1 + c ≠ 0 := fun h => h1 (by linear_combination h)
    simpa [hdk, h3, show d - 1 ≠ 0 by omega] using this
  have hi : ∀ i : Fin d, d * c * x i.succ ^ d = ∏ j : Fin d, x j.succ := fun i => by
    have := h i.succ
    rw [pd_succ] at this
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have e : x i.succ ^ d = x i.succ * x i.succ ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e]; linear_combination x i.succ * this
  have hP : ∏ j : Fin d, x j.succ = 0 := by
    by_contra hP
    apply h2
    have := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin d)) = Finset.univ) fun i _ => hi i
    rw [Finset.prod_mul_distrib, Finset.prod_pow] at this
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact mul_right_cancel₀ (pow_ne_zero d hP) (by rw [this, one_mul])
  apply hx
  refine funext fun i => Fin.cases hx0 (fun i => ?_) i
  have := hi i
  rw [hP] at this
  simpa [hdk, h0, show d ≠ 0 by omega] using this

lemma singular [CharZero k] (hd : 3 ≤ d) (c : k) (h : c = 0 ∨ c = -1 ∨ ((d : k) * c) ^ d = 1) :
    ∃ x, IsSing (fib k d c) x := by
  have hdk : (d : k) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let i₂ : Fin d := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂]
  rcases h with rfl | rfl | h
  · refine ⟨Fin.cons 0 (Pi.single i₂ 1), (sing0 hd _).2 ⟨fun h => ?_, by simp, i₀, i₁, h01, ?_, ?_⟩⟩
    · have := congrFun h i₂.succ
      simp at this
    · simp [h02]
    · simp [h12]
  · refine ⟨Fin.cons 1 0, fun h => by simpa using congrFun h 0, ?_, fun i => ?_⟩
    · rw [ev, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)]
      simp [Fin.sum_univ_succ, show d ≠ 0 by omega]
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [pd_zero]; simp
      · rw [pd_succ]
        have : ∃ m ∈ Finset.univ.erase i, (Fin.cons 1 0 : Fin (d + 1) → k) (Fin.succ m) = 0 := by
          by_cases hl : i₀ = i
          · exact ⟨i₁, by simp [← hl, h01.symm], by simp⟩
          · exact ⟨i₀, by simp [hl], by simp⟩
        rw [Finset.prod_eq_zero_iff.2 this]
        simp [show d - 1 ≠ 0 by omega]
  · set z : k := d * c with hz
    have hz0 : z ≠ 0 := fun h' => by rw [h', zero_pow (by omega)] at h; exact zero_ne_one h
    have hzd : z * z ^ (d - 1) = 1 := by rw [← pow_succ', ← h]; congr 1; omega
    have pr : ∀ i : Fin d, i ≠ i₀ → ∏ j ∈ Finset.univ.erase i, (Pi.mulSingle i₀ z : Fin d → k) j = z := fun i hi => by
      rw [Finset.prod_pi_mulSingle']; simp [hi.symm]
    have pr0 : ∏ j ∈ Finset.univ.erase i₀, (Pi.mulSingle i₀ z : Fin d → k) j = 1 := by
      rw [Finset.prod_pi_mulSingle']; simp
    refine ⟨Fin.cons 0 (Pi.mulSingle i₀ z), fun h => ?_, ?_, fun i => ?_⟩
    · have := congrFun h i₁.succ
      simp [h01.symm] at this
    · rw [ev]
      have e1 : ∀ i : Fin d, (Pi.mulSingle i₀ z : Fin d → k) i ^ d = 1 := fun i => by
        by_cases hi : i = i₀
        · subst hi; simp [h]
        · simp [Pi.mulSingle_eq_of_ne hi]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, e1, Finset.prod_pi_mulSingle', Finset.mem_univ, if_true]
      rw [zero_pow (by omega)]
      simp [hz]; ring
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [pd_zero]; simp [show d - 1 ≠ 0 by omega]
      · rw [pd_succ]
        simp only [Fin.cons_succ]
        by_cases hi : i = i₀
        · subst hi
          rw [pr0, Pi.mulSingle_eq_same]; linear_combination hzd + z ^ (d - 1) * hz
        · rw [pr i hi, Pi.mulSingle_eq_of_ne hi]; simp [hz]; ring

end ToricSmoothing

open ToricSmoothing OMA.S_mo_386733_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_386733_c2.main := by
  intro k _ _ _ d hd
  have hdk : (d : k) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  refine ⟨⟨homog, flat hd⟩, toric hd, sing0 hd, fun c => ⟨fun h => ?_, fun ⟨h0, h1, h2⟩ => smooth hd c h0 h1 h2⟩, ?_⟩
  · refine ⟨fun h' => h (singular hd c (Or.inl h')), fun h' => h (singular hd c (Or.inr (Or.inl h'))), fun h' =>
      h (singular hd c (Or.inr (Or.inr h')))⟩
  · classical
    have hf : {c : k | ((d : k) * c) ^ d = 1}.Finite := by
      have := (Polynomial.nthRoots d (1 : k)).toFinset.finite_toSet
      refine (this.preimage (f := fun c : k => d * c) fun a _ b _ h => mul_left_cancel₀ hdk h).subset fun c hc => ?_
      simp [Polynomial.mem_nthRoots (show 0 < d by omega)]
      exact hc
    refine ((Set.finite_singleton (0 : k)).union ((Set.finite_singleton (-1 : k)).union hf)).subset fun c hc => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or] at h
    exact smooth hd c h.1 h.2.1 h.2.2 hc
