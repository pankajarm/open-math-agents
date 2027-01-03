import OMAStatements.S_oeis_a316565_c2
import Mathlib

/-!
# Proof of A316565 (complete edition)

Proves all three claims for OEIS A316565:
1. `a(p) = (p - 1) * (p + 1)` for every prime `p`, adapting the current upstream proof of
   `oeis-a316565` on main (`@pankovpv` PR 303881, shortening `@PrimordialAA` PR 33517).
2. `a(p^k) ≤ (p^2 - 1) * p^(k - 1)` for every prime `p` and `k ≥ 1`: reducing mod `p` gives
   `h = g ^ (orderOf (π g))` of the form `1 + p • M`; by induction using the binomial theorem,
   `(1 + p^r • M)^p = 1 + p^(r + 1) • M'` for all `r ≥ 1` (including `p = 2`), so
   `h ^ (p^(k - 1)) = 1`, hence `orderOf g ∣ orderOf (π g) * p^(k - 1)`.
3. `a(m * n) ≤ a(m) * a(n)` for coprime `m, n ≥ 1`: by the Chinese Remainder Theorem
   `ZMod (m * n) ≃+* ZMod m × ZMod n`, `g ^ (orderOf (π₁ g) * orderOf (π₂ g)) = 1`, so
   `orderOf g ≤ orderOf (π₁ g) * orderOf (π₂ g) ≤ a m * a n`.

Credit: `@pankajarm`; extending `oeis-a316565` by `@bnb9001` (statement PR 14504),
`@PrimordialAA` (first proof PR 33517), and `@pankovpv` (PR 303881, current proof on main).
-/

namespace OMA.P_oeis_a316565_c2

open Matrix Finset OMA.S_oeis_a316565_c2

private lemma a_prime (p : ℕ) (hp : p.Prime) : a p = (p - 1) * (p + 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have psq : p * p - 1 = (p - 1) * (p + 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    simp only [Nat.add_sub_cancel]
    have : (q + 1) * (q + 1) = q * (q + 1 + 1) + 1 := by ring
    omega
  have hfr : Module.finrank (ZMod p) (GaloisField p 2) = 2 := GaloisField.finrank p (by norm_num)
  let b := Module.finBasisOfFinrankEq _ _ hfr
  have : Fintype (GaloisField p 2) := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField p 2)ˣ)
  let f : GaloisField p 2 →* Matrix (Fin 2) (Fin 2) (ZMod p) := (Algebra.leftMulMatrix b : _ →* _)
  refine IsGreatest.csSup_eq ⟨⟨Units.map f u, ?_⟩, ?_⟩
  · dsimp only
    rw [orderOf_injective (Units.map f) (Units.map_injective (Algebra.leftMulMatrix_injective b)) u,
      orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units, GaloisField.card p 2 (by norm_num),
      pow_two, psq]
  · rintro _ ⟨g, rfl⟩
    let M : Matrix (Fin 2) (Fin 2) (ZMod p) := g.val
    let φ : ZMod p × ZMod p → Matrix (Fin 2) (Fin 2) (ZMod p) := fun v => v.1 • 1 + v.2 • M
    have hCH : M * M = M.trace • M - M.det • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [trace, det_fin_two, mul_apply, Fin.sum_univ_two] <;> ring
    have hpow : ∀ k : ℕ, ∃ v, φ v = M ^ k := fun k => by
      induction k with
      | zero => exact ⟨(1, 0), by simp [φ]⟩
      | succ k ih =>
        obtain ⟨⟨x, y⟩, h⟩ := ih
        refine ⟨(-(y * M.det), x + y * M.trace), ?_⟩
        rw [pow_succ, ← h]; simp only [φ]
        rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hCH]; module
    have hinj : Set.InjOn (fun k : ℕ => M ^ k) (range (orderOf g) : Set ℕ) := fun k hk l hl h =>
      pow_injOn_Iio_orderOf (by simpa using hk) (by simpa using hl)
        (Units.ext (by simpa [M] using h))
    have hsub : (range (orderOf g)).image (fun k : ℕ => M ^ k) ⊆ (univ.image φ).erase 0 := by
      intro A hA
      obtain ⟨k, -, rfl⟩ := mem_image.1 hA
      exact mem_erase.2 ⟨by simpa [M] using (g ^ k).ne_zero,
        let ⟨v, hv⟩ := hpow k; mem_image.2 ⟨v, mem_univ _, hv⟩⟩
    have h0 : (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) ∈ univ.image φ :=
      mem_image.2 ⟨(0, 0), mem_univ _, by simp [φ]⟩
    calc orderOf g = ((range (orderOf g)).image (fun k : ℕ => M ^ k)).card := by
          rw [card_image_of_injOn hinj, card_range]
      _ ≤ ((univ.image φ).erase 0).card := card_le_card hsub
      _ = (univ.image φ).card - 1 := card_erase_of_mem h0
      _ ≤ p * p - 1 := Nat.sub_le_sub_right (card_image_le.trans (by simp [ZMod.card])) 1
      _ = (p - 1) * (p + 1) := psq

private lemma orderOf_le_a {n : ℕ} [NeZero n] (g : GL (Fin 2) (ZMod n)) : orderOf g ≤ a n := by
  unfold a
  exact le_csSup (Set.finite_range _).bddAbove ⟨g, rfl⟩

/-- If `A = 1 + (p ^ r : ZMod N) • M` with `p` prime and `r ≥ 1`, then
`A ^ p = 1 + (p ^ (r + 1) : ZMod N) • M'` for some matrix `M'`. -/
private lemma one_add_pow_p {p N r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (M : Matrix (Fin 2) (Fin 2) (ZMod N)) :
    ∃ M' : Matrix (Fin 2) (Fin 2) (ZMod N),
      (1 + ((p ^ r : ℕ) : ZMod N) • M) ^ p = 1 + ((p ^ (r + 1) : ℕ) : ZMod N) • M' := by
  have hcomm : Commute (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) (((p ^ r : ℕ) : ZMod N) • M) :=
    Commute.one_left _
  let c : ℕ → ℕ := fun j => (p.choose (j + 1) * (p ^ r) ^ (j + 1)) / p ^ (r + 1)
  refine ⟨∑ j ∈ range p, (c j : ZMod N) • M ^ (j + 1), ?_⟩
  rw [add_comm (1 : Matrix (Fin 2) (Fin 2) (ZMod N)), hcomm.symm.add_pow, sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [add_comm, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < p := mem_range.mp hj
  rw [smul_pow]
  have hcoeff : p ^ (r + 1) ∣ p.choose (j + 1) * (p ^ r) ^ (j + 1) := by
    by_cases hlast : j + 1 = p
    · rw [hlast, Nat.choose_self, one_mul, ← pow_mul]
      have hp2 : 2 ≤ p := hp.two_le
      exact Nat.pow_dvd_pow p (by nlinarith)
    · have hpdvd : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) (by omega)
      have hpr : p ^ r ∣ (p ^ r) ^ (j + 1) := dvd_pow_self _ (by omega)
      rw [pow_succ']
      exact mul_dvd_mul hpdvd hpr
  have hc_mul : p ^ (r + 1) * c j = p.choose (j + 1) * (p ^ r) ^ (j + 1) :=
    Nat.mul_div_cancel' hcoeff
  rw [smul_smul, ← Nat.cast_mul, hc_mul]
  have hcast_mat :
      (p.choose (j + 1) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
        ((p.choose (j + 1) : ℕ) : ZMod N) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul (ZMod N)]
  rw [hcast_mat, mul_smul_comm, mul_one, smul_smul]
  congr 1
  push_cast
  ring

private lemma a_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    a (p ^ k) ≤ (p ^ 2 - 1) * p ^ (k - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let hcast : ZMod (p ^ k) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  let π : GL (Fin 2) (ZMod (p ^ k)) →* GL (Fin 2) (ZMod p) :=
    Units.map (RingHom.mapMatrix hcast).toMonoidHom
  have hstep : ∀ t : ℕ, ∀ M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
      ∃ M' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
        (1 + ((p : ℕ) : ZMod (p ^ k)) • M) ^ (p ^ t) =
          1 + ((p ^ (t + 1) : ℕ) : ZMod (p ^ k)) • M' := by
    intro t
    induction t with
    | zero =>
      intro M
      exact ⟨M, by simp⟩
    | succ t ih =>
      intro M
      obtain ⟨M₁, hM₁⟩ := ih M
      rw [pow_succ, pow_mul, hM₁]
      exact one_add_pow_p hp (by omega) M₁
  have hpsq : (p - 1) * (p + 1) = p ^ 2 - 1 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    simp only [Nat.add_sub_cancel]
    have : (q + 1) ^ 2 = q * (q + 1 + 1) + 1 := by ring
    omega
  unfold a
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨g, rfl⟩
  set d := orderOf (π g)
  have hd_pos : 0 < d := orderOf_pos (π g)
  have hd_le : d ≤ p ^ 2 - 1 := by
    have h1 : d ≤ a p := orderOf_le_a (π g)
    rw [a_prime p hp, hpsq] at h1
    exact h1
  set h := g ^ d
  have hπh : π h = 1 := by
    dsimp [h, d]
    rw [map_pow, pow_orderOf_eq_one]
  have hmod : ∀ i j : Fin 2, hcast (h.val i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j) = 0 := by
    intro i j
    rw [map_sub]
    have h1 : (π h).val i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := by
      rw [hπh]; rfl
    have h2 : (π h).val i j = hcast (h.val i j) := rfl
    have h3 : hcast ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := by
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [← h2, h1, h3, sub_self]
  have hdiv : ∀ i j : Fin 2, ∃ c : ZMod (p ^ k),
      h.val i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j = (p : ZMod (p ^ k)) * c := by
    intro i j
    set x := h.val i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j
    have hx0 : hcast x = 0 := hmod i j
    have hdvd : p ∣ x.val := by
      have hcast_eq : (x.val : ZMod p) = 0 := by
        rw [← ZMod.natCast_zmod_val x] at hx0
        simpa [hcast] using hx0
      exact (ZMod.natCast_eq_zero_iff x.val p).mp hcast_eq
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ZMod (p ^ k)), ?_⟩
    calc
      x = (x.val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x).symm
      _ = ((p * q : ℕ) : ZMod (p ^ k)) := by rw [hq]
      _ = (p : ZMod (p ^ k)) * (q : ZMod (p ^ k)) := by push_cast; rfl
  choose Mfun hM using hdiv
  let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) := Matrix.of Mfun
  have hval : h.val = 1 + ((p : ℕ) : ZMod (p ^ k)) • M := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have := hM i j
    linear_combination this
  obtain ⟨M', hM'⟩ := hstep (k - 1) M
  have hpow_val : (h ^ (p ^ (k - 1))).val = 1 := by
    rw [Units.val_pow_eq_pow_val, hval, hM', Nat.sub_add_cancel hk, ZMod.natCast_self, zero_smul,
      add_zero]
  have hpow_one : g ^ (d * p ^ (k - 1)) = 1 := by
    rw [pow_mul]
    exact Units.ext hpow_val
  have hord_dvd : orderOf g ∣ d * p ^ (k - 1) := orderOf_dvd_of_pow_eq_one hpow_one
  have hord_le : orderOf g ≤ d * p ^ (k - 1) :=
    Nat.le_of_dvd (Nat.mul_pos hd_pos (pow_pos hp.pos _)) hord_dvd
  exact le_trans hord_le (Nat.mul_le_mul_right _ hd_le)

private lemma a_mul_le (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    a (m * n) ≤ a m * a n := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let e := ZMod.chineseRemainder hcop
  let f₁ : ZMod (m * n) →+* ZMod m := (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom
  let f₂ : ZMod (m * n) →+* ZMod n := (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom
  let π₁ : GL (Fin 2) (ZMod (m * n)) →* GL (Fin 2) (ZMod m) :=
    Units.map (RingHom.mapMatrix f₁).toMonoidHom
  let π₂ : GL (Fin 2) (ZMod (m * n)) →* GL (Fin 2) (ZMod n) :=
    Units.map (RingHom.mapMatrix f₂).toMonoidHom
  unfold a
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨g, rfl⟩
  set d₁ := orderOf (π₁ g)
  set d₂ := orderOf (π₂ g)
  have hd₁_pos : 0 < d₁ := orderOf_pos (π₁ g)
  have hd₂_pos : 0 < d₂ := orderOf_pos (π₂ g)
  have hd₁_le : d₁ ≤ a m := orderOf_le_a (π₁ g)
  have hd₂_le : d₂ ≤ a n := orderOf_le_a (π₂ g)
  have h1 : π₁ (g ^ (d₁ * d₂)) = 1 := by
    rw [map_pow, pow_mul, pow_orderOf_eq_one, one_pow]
  have h2 : π₂ (g ^ (d₁ * d₂)) = 1 := by
    rw [map_pow, mul_comm d₁ d₂, pow_mul, pow_orderOf_eq_one, one_pow]
  have hgD : g ^ (d₁ * d₂) = 1 := by
    apply Units.ext
    ext i j
    apply e.injective
    apply Prod.ext
    · have hp1 : (π₁ (g ^ (d₁ * d₂))).val i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod m)) i j := by
        rw [h1]; rfl
      change f₁ ((g ^ (d₁ * d₂)).val i j) = f₁ ((1 : Matrix (Fin 2) (Fin 2) (ZMod (m * n))) i j)
      have h1m : f₁ ((1 : Matrix (Fin 2) (Fin 2) (ZMod (m * n))) i j) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod m)) i j := by
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      rw [h1m]
      exact hp1
    · have hp2 : (π₂ (g ^ (d₁ * d₂))).val i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) i j := by
        rw [h2]; rfl
      change f₂ ((g ^ (d₁ * d₂)).val i j) = f₂ ((1 : Matrix (Fin 2) (Fin 2) (ZMod (m * n))) i j)
      have h1n : f₂ ((1 : Matrix (Fin 2) (Fin 2) (ZMod (m * n))) i j) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) i j := by
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      rw [h1n]
      exact hp2
  have hord_dvd : orderOf g ∣ d₁ * d₂ := orderOf_dvd_of_pow_eq_one hgD
  have hord_le : orderOf g ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos hd₁_pos hd₂_pos) hord_dvd
  exact le_trans hord_le (Nat.mul_le_mul hd₁_le hd₂_le)

end OMA.P_oeis_a316565_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a316565_c2.main :=
  ⟨OMA.P_oeis_a316565_c2.a_prime, OMA.P_oeis_a316565_c2.a_prime_pow, OMA.P_oeis_a316565_c2.a_mul_le⟩
