import OMAStatements.S_mo_287101_c2
import Mathlib

namespace CohLEFT
open TensorProduct OMA.S_mo_287101_c2

lemma finite_stage (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    ∃ e : S ⊗[R] CP R n ≃ₐ[S] CP S n, e (1 ⊗ₜ AdjoinRoot.root _) = AdjoinRoot.root _ := by
  have hz : ∀ (T : Type) [CommRing T], (AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial T)) ^ (n + 1) = 0 := by
    intro T _
    have := AdjoinRoot.eval₂_root (Polynomial.X ^ (n + 1) : Polynomial T)
    simpa using this
  let f0 : CP R n →ₐ[R] CP S n :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId R (CP S n)) (AdjoinRoot.root _) (by
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X]; exact hz S)
  let f : S ⊗[R] CP R n →ₐ[S] CP S n :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) f0 (fun _ _ => Commute.all _ _)
  let g : CP S n →ₐ[S] S ⊗[R] CP R n :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId S _) (1 ⊗ₜ AdjoinRoot.root _) (by
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rw [Algebra.TensorProduct.tmul_pow, hz R, tmul_zero])
  have f0r : f0 (AdjoinRoot.root _) = AdjoinRoot.root _ := by simp [f0]
  have fr : f (1 ⊗ₜ AdjoinRoot.root _) = AdjoinRoot.root _ := by simp [f, f0r]
  have gr : g (AdjoinRoot.root _) = 1 ⊗ₜ AdjoinRoot.root _ := by simp [g]
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, fr⟩
  · apply AdjoinRoot.algHom_ext
    simp [gr, fr]
  · apply Algebra.TensorProduct.ext
    · ext
    · apply AdjoinRoot.algHom_ext
      simp [gr, fr]

lemma mk_eq_iff {S : Type} [CommRing S] (n : ℕ) (p q : Polynomial S) :
    (AdjoinRoot.mk (Polynomial.X ^ (n + 1)) p = AdjoinRoot.mk (Polynomial.X ^ (n + 1)) q) ↔
      ∀ d < n + 1, p.coeff d = q.coeff d := by
  rw [AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
  simp [sub_eq_zero]

lemma limit_stage (S : Type) [CommRing S] (a : ∀ n, CP S n)
    (h : ∀ n, ∃ p : Polynomial S, AdjoinRoot.mk _ p = a (n + 1) ∧ AdjoinRoot.mk _ p = a n) :
    ∃! f : PowerSeries S, ∀ n, AdjoinRoot.mk _ (PowerSeries.trunc (n + 1) f) = a n := by
  choose p hp using h
  have step : ∀ n d, d < n + 1 → (p n).coeff d = (p d).coeff d := by
    intro n d hd
    induction n with
    | zero => obtain rfl : d = 0 := by omega
              rfl
    | succ n ih =>
      rcases Nat.lt_or_ge d (n + 1) with h1 | h1
      · rw [← ih h1]
        have : AdjoinRoot.mk (Polynomial.X ^ (n + 1 + 1)) (p (n + 1)) =
            AdjoinRoot.mk (Polynomial.X ^ (n + 1 + 1)) (p n) := (hp (n + 1)).2.trans (hp n).1.symm
        exact (mk_eq_iff (n + 1) _ _).mp this d hd
      · obtain rfl : d = n + 1 := by omega
        rfl
  refine ⟨PowerSeries.mk fun n => (p n).coeff n, fun n => ?_, fun f hf => ?_⟩
  · rw [← (hp n).2, mk_eq_iff]
    intro d hd
    rw [PowerSeries.coeff_trunc, if_pos hd, PowerSeries.coeff_mk, step n d hd]
  · ext n
    have := hf n
    rw [← (hp n).2, mk_eq_iff] at this
    have := this n (Nat.lt_succ_self n)
    rw [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_self n)] at this
    rw [this, PowerSeries.coeff_mk]

lemma image_span (R E : Type) [CommRing R] [AddCommGroup E] [Module R E] (I : Type)
    (t : E ⊗[R] (I → R)) : ∃ s : Finset E, ∀ i,
      TensorProduct.piScalarRightHom R R E I t i ∈ Submodule.span R (s : Set E) := by
  classical
  induction t with
  | zero => exact ⟨∅, by simp⟩
  | tmul x f =>
    refine ⟨{x}, fun i => ?_⟩
    rw [TensorProduct.piScalarRightHom_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | add a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨r, hr⟩ := hb
    refine ⟨s ∪ r, fun i => ?_⟩
    rw [_root_.map_add, Pi.add_apply]
    exact add_mem (Submodule.span_mono (by simp) (hs i)) (Submodule.span_mono (by simp) (hr i))

lemma wedge (R E : Type) [CommRing R] [AddCommGroup E] [Module R E] :
    (∀ I : Type, Function.Surjective (TensorProduct.piScalarRightHom R R E I)) ↔
      Module.Finite R E := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h E id
    obtain ⟨s, hs⟩ := image_span R E E t
    refine ⟨⟨s, eq_top_iff.mpr fun x _ => ?_⟩⟩
    have := hs x
    rwa [ht] at this
  · intro h I g
    obtain ⟨n, m, hm⟩ := Module.Finite.exists_fin (R := R) (M := E)
    have : ∀ i, ∃ c : Fin n → R, ∑ k, c k • m k = g i := fun i =>
      (Submodule.mem_span_range_iff_exists_fun R).mp (hm ▸ Submodule.mem_top)
    choose c hc using this
    refine ⟨∑ k, m k ⊗ₜ fun i => c i k, ?_⟩
    funext i
    rw [map_sum, Finset.sum_apply, ← hc i]
    simp

lemma alg_int [Algebra L ℚ] (h : ∀ i, algebraMap L ℚ (MvPolynomial.X i) = 0) (l : L) :
    ∃ k : ℤ, algebraMap L ℚ l = k := by
  induction l using MvPolynomial.induction_on with
  | C a => exact ⟨a, by
      have := RingHom.congr_fun (RingHom.ext_int ((algebraMap L ℚ).comp MvPolynomial.C)
        (Int.castRingHom ℚ)) a
      simpa using this⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [_root_.map_add, ha, hb]; push_cast; rfl⟩
  | mul_X p i _ => exact ⟨0, by rw [_root_.map_mul, h, mul_zero]; simp⟩

lemma no_bound (D : ℕ) (hD : 0 < D) (h : ∀ n : ℕ, ∃ k : ℤ, (D : ℚ) * (1 / ((n : ℚ) + 1)) = k) :
    False := by
  obtain ⟨k, hk⟩ := h D
  have hp : (0 : ℚ) < (D : ℚ) + 1 := by positivity
  rw [mul_one_div, div_eq_iff hp.ne'] at hk
  have hk' : (D : ℤ) = k * (D + 1) := by exact_mod_cast hk
  have hk0 : 0 < k := by
    by_contra hc
    have : k * ((D : ℤ) + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega
  nlinarith

lemma den_mul (q : ℚ) (k : ℤ) : ∃ m : ℤ, (q.den : ℚ) * (k * q) = m :=
  ⟨k * q.num, by push_cast; rw [← Rat.den_mul_eq_num q]; ring⟩

lemma add_bound {A B : ℕ} {x y : ℚ} (hx : ∃ k : ℤ, (A : ℚ) * x = k)
    (hy : ∃ k : ℤ, (B : ℚ) * y = k) : ∃ k : ℤ, ((A * B : ℕ) : ℚ) * (x + y) = k := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨B * a + A * b, by push_cast; rw [← ha, ← hb]; ring⟩

lemma bound_inf [Algebra L ℚ] (h : ∀ i, algebraMap L ℚ (MvPolynomial.X i) = 0)
    (t : ℚ ⊗[L] PowerSeries L) : ∃ D : ℕ, 0 < D ∧
      ∀ n, ∃ k : ℤ, (D : ℚ) * PowerSeries.coeff n (compareInfinite L ℚ t) = k := by
  induction t with
  | zero => exact ⟨1, one_pos, fun n => ⟨0, by simp⟩⟩
  | tmul q f =>
    refine ⟨q.den, q.den_pos, fun n => ?_⟩
    obtain ⟨k, hk⟩ := alg_int h (PowerSeries.coeff n f)
    have e : PowerSeries.coeff n (compareInfinite L ℚ (q ⊗ₜ f)) = k * q := by
      have : compareInfinite L ℚ (q ⊗ₜ f) =
          algebraMap ℚ (PowerSeries ℚ) q * PowerSeries.map (algebraMap L ℚ) f := by
        unfold compareInfinite
        rw [Algebra.TensorProduct.lift_tmul]; rfl
      rw [this, PowerSeries.algebraMap_apply]
      simp [hk, mul_comm]
    rw [e]; exact den_mul q k
  | add a b ha hb =>
    obtain ⟨A, hA, ha⟩ := ha
    obtain ⟨B, hB, hb⟩ := hb
    refine ⟨A * B, Nat.mul_pos hA hB, fun n => ?_⟩
    rw [_root_.map_add, _root_.map_add]
    exact add_bound (ha n) (hb n)

lemma bound_pi [Algebra L ℚ] (h : ∀ i, algebraMap L ℚ (MvPolynomial.X i) = 0)
    (t : ℚ ⊗[L] (ℕ → L)) : ∃ D : ℕ, 0 < D ∧
      ∀ n, ∃ k : ℤ, (D : ℚ) * TensorProduct.piScalarRightHom L L ℚ ℕ t n = k := by
  induction t with
  | zero => exact ⟨1, one_pos, fun n => ⟨0, by simp⟩⟩
  | tmul q f =>
    refine ⟨q.den, q.den_pos, fun n => ?_⟩
    obtain ⟨k, hk⟩ := alg_int h (f n)
    rw [TensorProduct.piScalarRightHom_tmul]
    change ∃ k : ℤ, (q.den : ℚ) * (f n • q) = k
    rw [Algebra.smul_def, hk]
    exact den_mul q k
  | add a b ha hb =>
    obtain ⟨A, hA, ha⟩ := ha
    obtain ⟨B, hB, hb⟩ := hb
    refine ⟨A * B, Nat.mul_pos hA hB, fun n => ?_⟩
    rw [_root_.map_add, Pi.add_apply]
    exact add_bound (ha n) (hb n)

end CohLEFT

open CohLEFT OMA.S_mo_287101_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_287101_c2.main := by
  refine ⟨finite_stage, limit_stage, wedge, ?_⟩
  intro _ h
  constructor
  · intro hf
    obtain ⟨t, ht⟩ := (wedge L ℚ).mpr hf ℕ (fun n => 1 / ((n : ℚ) + 1))
    obtain ⟨D, hD, hb⟩ := bound_pi h t
    rw [ht] at hb
    exact no_bound D hD hb
  · intro t ht
    obtain ⟨D, hD, hb⟩ := bound_inf h t
    rw [ht] at hb
    simp only [PowerSeries.coeff_mk] at hb
    exact no_bound D hD hb
