import OMAStatements.S_mo_200256
import Mathlib

namespace OMA_H_S
open OMA.S_mo_200256

section
variable {A : Type} [CommRing A] [CharP A 2] [ExpChar A 2] [PerfectRing A 2]

lemma van (f : ℕ →₀ A) {n : ℕ} (h : f.support.sup id + 1 ≤ n) : f n = 0 := by
  by_contra hn
  have : id n ≤ f.support.sup id := Finset.le_sup (Finsupp.mem_support_iff.2 hn)
  simp at this; omega

lemma big (m k : ℕ) (hm : 0 < m) : k < m * 2 ^ k :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ hm)

lemma red_eq (f : ℕ →₀ A) (m K : ℕ) (hm : 0 < m) (hK : f.support.sup id + 1 ≤ K) :
    red f m = ∑ k ∈ Finset.range K, (frobeniusEquiv A 2).symm^[k] (f (m * 2 ^ k)) := by
  refine Finset.sum_subset (Finset.range_mono hK) (fun k _ hk => ?_)
  rw [Finset.mem_range, not_lt] at hk
  have := big m k hm
  rw [van f (by omega), iterate_map_zero]

lemma red_add (f g : ℕ →₀ A) (m : ℕ) (hm : 0 < m) : red (f+g) m = red f m + red g m := by
  set K := (f+g).support.sup id + 1 + (f.support.sup id + 1) + (g.support.sup id + 1)
  rw [red_eq (f+g) m K hm (by omega), red_eq f m K hm (by omega), red_eq g m K hm (by omega),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by rw [Finsupp.add_apply, iterate_map_add])

lemma red_odd (f : ℕ →₀ A) (hf : ∀ m, Even m → f m = 0) (m : ℕ) : red f m = f m := by
  unfold red
  rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp
  · intro k _
    rw [hf _ (by rw [pow_succ]; exact (even_two.mul_left _).mul_left _), iterate_map_zero]

lemma wp_apply (g : ℕ →₀ A) (n : ℕ) :
    wp g n = (if Even n then g (n/2) ^ 2 else 0) - g n := by
  unfold wp
  rw [Finsupp.sub_apply]
  congr 1
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    have : j + j = 2 * j := by ring
    rw [this, Finsupp.mapDomain_apply (fun x y hxy => by simpa using hxy),
      Finsupp.mapRange_apply]
    simp
  · rw [Finsupp.mapDomain_notin_range]
    rintro ⟨j, rfl⟩
    exact h (even_two_mul j)

lemma wp_add (g h : ℕ →₀ A) : wp (g+h) = wp g + wp h := by
  ext n
  simp only [Finsupp.add_apply, wp_apply]
  split_ifs
  · rw [CharTwo.add_sq]; ring
  · ring

lemma red_wp (g : ℕ →₀ A) (m : ℕ) (hm : Odd m) : red (wp g) m = 0 := by
  have hm0 : 0 < m := hm.pos
  set M := (wp g).support.sup id + 1 + (g.support.sup id + 1)
  rw [red_eq (wp g) m (M+1) hm0 (by omega)]
  have key : ∀ K, ∑ k ∈ Finset.range (K+1), (frobeniusEquiv A 2).symm^[k] (wp g (m * 2 ^ k))
      = - (frobeniusEquiv A 2).symm^[K] (g (m * 2 ^ K)) := by
    intro K
    induction K with
    | zero => simp [wp_apply, Nat.not_even_iff_odd.2 hm]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, wp_apply]
      have e : m * 2 ^ (K+1) = 2 * (m * 2^K) := by rw [pow_succ]; ring
      rw [if_pos (e ▸ even_two_mul _), show m * 2 ^ (K+1) / 2 = m * 2^K by omega,
        iterate_map_sub, Function.iterate_succ_apply _ K (g (m * 2 ^ K) ^ 2),
        show (frobeniusEquiv A 2).symm (g (m * 2 ^ K) ^ 2) = g (m * 2 ^ K) from
          (by apply (frobeniusEquiv A 2).injective; rw [RingEquiv.apply_symm_apply]; rfl)]
      ring
  rw [key]
  have := big m M hm0
  rw [van g (by omega), iterate_map_zero, neg_zero]

lemma ex (n : ℕ) : ∀ a : A, 0 < n → ∃ g r : ℕ →₀ A, g 0 = 0 ∧ Finsupp.single n a = r + wp g ∧
    ∀ m, Even m → r m = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ho
    · have hj0 : 0 < j := by omega
      set b := (frobeniusEquiv A 2).symm a
      obtain ⟨g, r, hg, he, hr⟩ := ih j (by omega) b hj0
      refine ⟨g + Finsupp.single j b, r, ?_, ?_, hr⟩
      · rw [Finsupp.add_apply, hg, Finsupp.single_eq_of_ne (by omega), add_zero]
      · have : wp (Finsupp.single j b) = Finsupp.single n a - Finsupp.single j b := by
          unfold wp
          rw [Finsupp.mapRange_single, Finsupp.mapDomain_single,
            show 2 * j = n by omega, show b ^ 2 = a from frobeniusEquiv_symm_pow_p A 2 a]
        rw [wp_add, this, ← add_assoc, ← he]
        abel
    · refine ⟨0, Finsupp.single n a, rfl, ?_, fun m hm => ?_⟩
      · have : wp (0 : ℕ →₀ A) = 0 := by
          ext; simp [wp_apply]
        rw [this, add_zero]
      · rw [Finsupp.single_eq_of_ne]
        rintro rfl
        exact Nat.not_even_iff_odd.2 ho hm

lemma ex_all (f : ℕ →₀ A) : f 0 = 0 → ∃ g r : ℕ →₀ A, g 0 = 0 ∧ f = r + wp g ∧
    ∀ m, Even m → r m = 0 := by
  induction f using Finsupp.induction with
  | zero =>
    intro _
    refine ⟨0, 0, rfl, ?_, fun _ _ => rfl⟩
    ext; simp [wp_apply]
  | single_add n a f hn ha ih =>
    intro h0
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hn, add_zero] at h0
        exact absurd h0 ha
      · exact h
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), zero_add] at h0
    obtain ⟨g, r, hg, he, hr⟩ := ih h0
    obtain ⟨g', r', hg', he', hr'⟩ := ex n a hn0
    refine ⟨g' + g, r' + r, by simp [hg, hg'], ?_, fun m hm => by simp [hr m hm, hr' m hm]⟩
    rw [wp_add, he', he]; abel

lemma swan_eq (f : ℕ →₀ A) (hf : ∀ m, Even m → f m = 0) (s : ℕ) (hs : Odd s) (h1 : f s ≠ 0)
    (h2 : ∀ m, s < m → f m = 0) : swan f = s := by
  classical
  unfold swan
  apply le_antisymm
  · refine Finset.sup_le (fun m hm => ?_)
    rw [Finset.mem_filter, red_odd f hf] at hm
    exact le_of_not_gt (fun h => hm.2.2 (h2 m h))
  · refine Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨?_, hs, by rwa [red_odd f hf]⟩)
    rw [Finset.mem_range]
    by_contra h
    exact h1 (van f (by omega))

lemma two {a c : ℕ} (hc : Odd c) (ha : Odd a) (h : c ≤ a) (u v : A) (hu : u ≠ 0)
    (huv : c = a → u + v ≠ 0) :
    swan (Finsupp.single a u + Finsupp.single c v) = a := by
  refine swan_eq _ (fun m hm => ?_) a ha ?_ (fun m hm => ?_)
  · have h1 : a ≠ m := fun e => Nat.not_even_iff_odd.2 ha (e ▸ hm)
    have h2 : c ≠ m := fun e => Nat.not_even_iff_odd.2 hc (e ▸ hm)
    simp [Finsupp.single_apply, h1, h2]
  · by_cases e : c = a
    · subst e; simpa using huv rfl
    · simp [Finsupp.single_apply, e, hu]
  · have h1 : a ≠ m := by omega
    have h2 : c ≠ m := by omega
    simp [Finsupp.single_apply, h1, h2]
end
end OMA_H_S

open OMA.S_mo_200256 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_200256.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ _ _
    refine ⟨fun f hf => ?_, fun r g hr hg e => ?_⟩
    · obtain ⟨g, r, hg, he, hr⟩ := ex_all f hf
      refine ⟨g, r, hg, he, fun m hm => ?_, hr⟩
      rw [he, red_add _ _ _ hm.pos, red_wp g m hm, add_zero, red_odd r hr]
    · ext m
      rcases Nat.even_or_odd m with h | h
      · exact hr m h
      · rw [← red_odd r hr m, e, red_wp g m h]; rfl
  · intro A B _ _ _ _ _ _ _ _ φ f1 f2
    have key : ∀ f : ℕ →₀ A, swan (Finsupp.mapRange φ (map_zero φ) f) ≤ swan f := by
      intro f
      classical
      unfold swan
      refine Finset.sup_le (fun m hm => ?_)
      rw [Finset.mem_filter] at hm
      obtain ⟨_, ho, hne⟩ := hm
      have hfr : ∀ (k : ℕ) (x : A), (frobeniusEquiv B 2).symm^[k] (φ x)
          = φ ((frobeniusEquiv A 2).symm^[k] x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          have : (frobeniusEquiv B 2).symm (φ x) = φ ((frobeniusEquiv A 2).symm x) := by
            apply (frobeniusEquiv B 2).injective
            rw [RingEquiv.apply_symm_apply, frobeniusEquiv_apply, frobenius_def, ← map_pow,
              frobeniusEquiv_symm_pow_p]
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, this, ih]
      set g := Finsupp.mapRange φ (map_zero φ) f
      set K := f.support.sup id + 1 + (g.support.sup id + 1)
      have e : red g m = φ (red f m) := by
        rw [red_eq g m K ho.pos (by omega), red_eq f m K ho.pos (by omega), map_sum]
        exact Finset.sum_congr rfl (fun k _ => by rw [Finsupp.mapRange_apply, hfr])
      have hf : red f m ≠ 0 := fun h => hne (by rw [e, h, map_zero])
      refine Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨?_, ho, hf⟩)
      rw [Finset.mem_range]
      by_contra h
      apply hf
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have : m ≤ m * 2^k := Nat.le_mul_of_pos_right _ (by positivity)
      rw [van f (by omega), iterate_map_zero]
    intro s1 s2 s3 t1 t2 t3
    have h1 : t1 ≤ s1 := key f1
    have h2 : t2 ≤ s2 := key f2
    have h3 : t3 ≤ s3 := by
      have := key (f1+f2)
      rwa [Finsupp.mapRange_add (fun x y => map_add φ x y)] at this
    exact ⟨min_le_min h1 (min_le_min h2 h3), max_le_max h1 (max_le_max h2 h3)⟩
  · intro k _ _ _ _ ω h0 h1
    let φ := PerfectClosure.lift (Polynomial k) 2 k (Polynomial.evalRingHom 0)
    have hφ : ∀ p, φ (PerfectClosure.of (Polynomial k) 2 p) = p.eval 0 := by
      intro p
      have := (PerfectClosure.lift (Polynomial k) 2 k).symm_apply_apply (Polynomial.evalRingHom 0)
      exact RingHom.congr_fun this p
    refine ⟨φ, hφ, fun a b c d ha hb hc hd hab hcd hca hdb => ?_⟩
    set ι := PerfectClosure.of (Polynomial k) 2
    have hι : Function.Injective ι := by
      intro p q h
      have := (PerfectClosure.eq_iff (Polynomial k) 2 (0,p) (0,q)).1 h
      simpa using this
    set x := ι Polynomial.X
    set w := ι (Polynomial.C ω)
    have hw : (1:k) + ω ≠ 0 := by
      intro h
      apply h1
      rw [← CharTwo.neg_eq (1:k)]
      exact eq_neg_of_add_eq_zero_right h
    have nz : ∀ p : Polynomial k, p.coeff 1 ≠ 0 → ι p ≠ 0 := by
      intro p hp h
      rw [← map_zero ι] at h
      exact hp (by rw [hι h, Polynomial.coeff_zero])
    have px : φ x = 0 := by rw [hφ]; simp
    have pw : φ w = ω := by rw [hφ]; simp
    refine ⟨Finsupp.single a x + Finsupp.single c 1, Finsupp.single b (w * x) + Finsupp.single d w,
      ?_⟩
    have m1 : Finsupp.mapRange φ (map_zero φ) (Finsupp.single a x + Finsupp.single c 1)
        = Finsupp.single c 1 := by
      rw [Finsupp.mapRange_add (fun x y => map_add φ x y), Finsupp.mapRange_single,
        Finsupp.mapRange_single, px, map_one, Finsupp.single_zero, zero_add]
    have m2 : Finsupp.mapRange φ (map_zero φ) (Finsupp.single b (w*x) + Finsupp.single d w)
        = Finsupp.single d ω := by
      rw [Finsupp.mapRange_add (fun x y => map_add φ x y), Finsupp.mapRange_single,
        Finsupp.mapRange_single, map_mul, px, pw, mul_zero, Finsupp.single_zero, zero_add]
    have single : ∀ (R : Type) [CommRing R] [CharP R 2] [ExpChar R 2] [PerfectRing R 2]
        (n : ℕ) (u : R), Odd n → u ≠ 0 → swan (Finsupp.single n u) = n := by
      intro R _ _ _ _ n u hn hu
      simpa using two (A := R) hn hn le_rfl u 0 hu (fun _ => by simpa using hu)
    rw [m1, m2]
    refine ⟨?_, ?_, ?_, single k c 1 hc one_ne_zero, single k d ω hd h0, ?_⟩
    · refine two hc ha hca x 1 (nz _ (by simp)) (fun _ => ?_)
      have : x + 1 = ι (Polynomial.X + 1) := by rw [map_add, map_one]
      rw [this]; exact nz _ (by simp [Polynomial.coeff_one])
    · have : w * x = ι (Polynomial.C ω * Polynomial.X) := by rw [map_mul]
      refine two hd hb hdb (w*x) w (this ▸ nz _ (by simpa using h0)) (fun _ => ?_)
      have e : w * x + w = ι (Polynomial.C ω * Polynomial.X + Polynomial.C ω) := by
        rw [map_add, map_mul]
      rw [e]; exact nz _ (by simpa [Polynomial.coeff_C] using h0)
    · have key : ∀ m, ((Finsupp.single a x + Finsupp.single c 1
          + (Finsupp.single b (w * x) + Finsupp.single d w)) : ℕ →₀ PerfectClosure (Polynomial k) 2) m
          = ι ((if a = m then Polynomial.X else 0) + (if c = m then 1 else 0)
            + ((if b = m then Polynomial.C ω * Polynomial.X else 0)
              + (if d = m then Polynomial.C ω else 0))) := by
        intro m
        simp only [Finsupp.add_apply, Finsupp.single_apply, map_add, apply_ite ι, map_mul, map_one,
          map_zero, x, w]
      have odd_ne : ∀ n m : ℕ, Odd n → Even m → n ≠ m :=
        fun n m hn hm e => Nat.not_even_iff_odd.2 hn (e ▸ hm)
      refine swan_eq _ (fun m hm => ?_) b hb ?_ (fun m hm => ?_)
      · rw [key, if_neg (odd_ne a m ha hm), if_neg (odd_ne c m hc hm),
          if_neg (odd_ne b m hb hm), if_neg (odd_ne d m hd hm)]
        simp
      · rw [key]
        apply nz
        by_cases e : a = b
        · simp only [if_pos e, if_true, Polynomial.coeff_add, apply_ite (fun p : Polynomial k => p.coeff 1),
            Polynomial.coeff_X_one, Polynomial.coeff_one, Polynomial.coeff_C,
            Polynomial.coeff_C_mul, mul_one, one_ne_zero, if_false, Polynomial.coeff_zero, ite_self,
            add_zero]
          exact hw
        · simp only [if_neg e, if_true, Polynomial.coeff_add, apply_ite (fun p : Polynomial k => p.coeff 1),
            Polynomial.coeff_one, Polynomial.coeff_C,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, one_ne_zero, if_false,
            Polynomial.coeff_zero, ite_self, add_zero, zero_add]
          exact h0
      · rw [key, if_neg (show a ≠ m by omega), if_neg (show c ≠ m by omega),
          if_neg (show b ≠ m by omega), if_neg (show d ≠ m by omega)]
        simp
    · rw [add_comm]
      exact two (A := k) hc hd hcd ω 1 h0 (fun _ => by rw [add_comm]; exact hw)
