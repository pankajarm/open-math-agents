import OMAStatements.S_arxiv_2512_18243_c2
import Mathlib

namespace NashToric
open OMA.S_arxiv_2512_18243_c2

lemma dcong {r x y : ℤ} (h : r ∣ x) (e : y = x) : r ∣ y := e ▸ h

lemma memN {r a : ℕ} (hr : 2 ≤ r) (w : Fin 3 → ℚ) : w ∈ quotientLattice r a ↔
    ∃ X Y Z : ℤ, w = ![(X : ℚ) / r, (Y : ℚ) / r, (Z : ℚ) / r] ∧ (r : ℤ) ∣ X + Y ∧ (r : ℤ) ∣ Z - a * X := by
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, k, h⟩
    refine ⟨n 0 * r + k, n 1 * r - k, n 2 * r + k * a, ?_, ⟨n 0 + n 1, by ring⟩, ⟨n 2 - a * n 0, by ring⟩⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp at h0 h1 h2
    ext i; fin_cases i
    · simp [h0]; field_simp
    · simp [h1]; field_simp; ring
    · simp [h2]; field_simp
  · rintro ⟨X, Y, Z, rfl, ⟨s, hs⟩, ⟨t, ht⟩⟩
    refine ⟨![0, s, t], X, ?_⟩
    have hs' : (X : ℚ) + Y = r * s := by exact_mod_cast hs
    have ht' : (Z : ℚ) - a * X = r * t := by exact_mod_cast ht
    intro i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linarith
    · simp; field_simp; linarith

lemma sumq (c : Fin 3 → ℚ) : ∑ i, c i • quotientRays i = c := by
  ext i; fin_cases i <;> simp [quotientRays, Fin.sum_univ_three]

lemma coneq (w : Fin 3 → ℚ) : w ∈ coneOver quotientRays Set.univ ↔ ∀ i, 0 ≤ w i := by
  constructor
  · rintro ⟨c, h, -, rfl⟩; rw [sumq]; exact h
  · intro h; exact ⟨w, h, by simp, (sumq w).symm⟩

lemma intOf {r a : ℕ} (hr : 2 ≤ r) (hc : Nat.Coprime a r) {X Y Z : ℤ} (h1 : (r : ℤ) ∣ X + Y)
    (h2 : (r : ℤ) ∣ Z - a * X) (h : X = 0 ∨ Y = 0 ∨ Z = 0) : (r : ℤ) ∣ X ∧ (r : ℤ) ∣ Y ∧ (r : ℤ) ∣ Z := by
  have hX : (r : ℤ) ∣ X := by
    rcases h with h | h | h
    · simp [h]
    · simpa [h] using h1
    · rw [h, zero_sub, dvd_neg] at h2
      exact (Nat.isCoprime_iff_coprime.2 hc.symm).dvd_of_dvd_mul_left h2
  exact ⟨hX, (dvd_add_right hX).1 h1, by have := dvd_add h2 (hX.mul_left (a : ℤ)); simpa using this⟩

lemma memS {r a : ℕ} (hr : 2 ≤ r) (hc : Nat.Coprime a r) (w : Fin 3 → ℚ) :
    w ∈ singularPoints (quotientLattice r a) quotientRays ↔ w ∈ quotientLattice r a ∧ ∀ i, 0 < w i := by
  have hr0 : (0 : ℚ) < r := by positivity
  constructor
  · rintro ⟨hw, I, -, hI, c, hc1, hc2, rfl⟩
    refine ⟨hw, ?_⟩
    rw [sumq]
    by_cases hu : ∀ i, i ∈ I
    · exact fun i => hc1 i (hu i)
    · exfalso; apply hI
      push Not at hu
      obtain ⟨j, hj⟩ := hu
      refine ⟨fun c _ h i => by rw [sumq] at h; simp [h], ?_⟩
      rintro u hu ⟨e, he1, he2, hue⟩
      rw [sumq] at hue; subst hue
      obtain ⟨X, Y, Z, rfl, h1, h2⟩ := (memN hr u).1 hu
      have h0 := he2 j hj
      obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := intOf hr hc h1 h2 (by
        fin_cases j
        · left; simpa [hr0.ne'] using h0
        · right; left; simpa [hr0.ne'] using h0
        · right; right; simpa [hr0.ne'] using h0)
      have e0 := he1 0; have e1 := he1 1; have e2 := he1 2
      simp [hr0.ne'] at e0 e1 e2
      lift x to ℕ using e0; lift y to ℕ using e1; lift z to ℕ using e2
      have key : ∀ i, ((![x, y, z] i : ℕ) : ℚ) =
          (![(((r : ℤ) * (x : ℤ) : ℤ) : ℚ) / r, (((r : ℤ) * (y : ℤ) : ℤ) : ℚ) / r,
            (((r : ℤ) * (z : ℤ) : ℤ) : ℚ) / r] : Fin 3 → ℚ) i := by
        intro i; fin_cases i <;> simp [hr0.ne']
      refine ⟨![x, y, z], fun i hi => ?_, ?_⟩
      · have := he2 i hi
        rw [← key] at this; exact_mod_cast this
      · rw [sumq]; ext i; exact (key i).symm
  · rintro ⟨hw, hp⟩
    refine ⟨hw, Set.univ, ⟨0, by simp⟩, ?_, w, fun i _ => hp i, by simp, (sumq w).symm⟩
    rintro ⟨-, h⟩
    obtain ⟨c, -, h⟩ := h ![((1 : ℤ) : ℚ) / r, ((-1 + r : ℤ) : ℚ) / r, ((a : ℤ) : ℚ) / r]
      ((memN hr _).2 ⟨1, -1 + r, a, rfl, by simp, by simp⟩) ((coneq _).2 (by
        have : (1 : ℚ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
        intro i; fin_cases i
        · simp
        · simp; apply div_nonneg <;> linarith
        · simp; positivity))
    rw [sumq] at h
    have h0 := congrFun h 0
    simp at h0
    have h3 : (1 : ℚ) = c 0 * r := by rw [← h0]; field_simp
    have h4 : 1 = c 0 * r := by exact_mod_cast h3
    have := Nat.eq_one_of_mul_eq_one_left h4.symm
    omega

/-- integer form of `S` -/
lemma memS' {r a : ℕ} (hr : 2 ≤ r) (hc : Nat.Coprime a r) (w : Fin 3 → ℚ) :
    w ∈ singularPoints (quotientLattice r a) quotientRays ↔
    ∃ X Y Z : ℤ, w = ![(X : ℚ) / r, (Y : ℚ) / r, (Z : ℚ) / r] ∧ (r : ℤ) ∣ X + Y ∧ (r : ℤ) ∣ Z - a * X ∧
      0 < X ∧ 0 < Y ∧ 0 < Z := by
  have hr0 : (0 : ℚ) < r := by positivity
  rw [memS hr hc, memN hr]
  constructor
  · rintro ⟨⟨X, Y, Z, rfl, h1, h2⟩, h⟩
    have e0 := h 0; have e1 := h 1; have e2 := h 2
    simp [hr0, div_pos_iff_of_pos_right] at e0 e1 e2
    exact ⟨X, Y, Z, rfl, h1, h2, e0, e1, e2⟩
  · rintro ⟨X, Y, Z, rfl, h1, h2, e0, e1, e2⟩
    refine ⟨⟨X, Y, Z, rfl, h1, h2⟩, fun i => ?_⟩
    fin_cases i <;> simp [hr0, div_pos_iff_of_pos_right, e0, e1, e2]

lemma disc_eq {r : ℕ} (hr : 2 ≤ r) (X Y Z : ℤ) :
    discrepancy ![(X : ℚ) / r, (Y : ℚ) / r, (Z : ℚ) / r] = ((X + Y + Z - r : ℤ) : ℚ) / r := by
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  simp [discrepancy]; field_simp

lemma nash_of_le {r a : ℕ} (hr : 2 ≤ r) (hc : Nat.Coprime a r) (w : Fin 3 → ℚ)
    (hw : w ∈ singularPoints (quotientLattice r a) quotientRays) (hd : discrepancy w ≤ 1) :
    IsNash (quotientLattice r a) quotientRays w := by
  have hr0 : (0 : ℚ) < r := by positivity
  refine ⟨hw, fun u hu hN hC => ?_⟩
  obtain ⟨X, Y, Z, rfl, h1, h2, p1, p2, p3⟩ := (memS' hr hc w).1 hw
  obtain ⟨A, B, C, rfl, k1, k2, q1, q2, q3⟩ := (memS' hr hc u).1 hu
  rw [disc_eq hr, div_le_one hr0] at hd
  have hd' : X + Y + Z - r ≤ r := by exact_mod_cast hd
  rw [coneq] at hC
  have e0 := hC 0; have e1 := hC 1; have e2 := hC 2
  simp [div_le_div_iff_of_pos_right hr0] at e0 e1 e2
  have t1 := Int.le_of_dvd (by omega) k1
  have d1 : (r : ℤ) ∣ (X - A) + (Y - B) := by
    exact dcong (dvd_sub h1 k1) (by ring)
  have d2 : (r : ℤ) ∣ (Z - C) - a * (X - A) := by
    exact dcong (dvd_sub h2 k2) (by ring)
  have : X = A ∧ Y = B := by
    rcases (by omega : (X - A) + (Y - B) = 0 ∨ 0 < (X - A) + (Y - B)) with h | h
    · omega
    · have := Int.le_of_dvd h d1; omega
  obtain ⟨rfl, rfl⟩ := this
  simp at d2
  have : Z = C := by
    rcases (by omega : Z - C = 0 ∨ 0 < Z - C) with h | h
    · omega
    · have := Int.le_of_dvd h d2; omega
  rw [this]

lemma point_eq {r a k : ℕ} : quotientPoint r a k =
    ![((k : ℤ) : ℚ) / r, ((r - k : ℤ) : ℚ) / r, ((a * k % r : ℤ) : ℚ) / r] := by
  simp only [quotientPoint]; push_cast; rfl

lemma modpos {r a k : ℕ} (hc : Nat.Coprime a r) (h0 : 0 < k) (h1 : k < r) : 0 < a * k % r := by
  rcases Nat.eq_zero_or_pos (a * k % r) with h | h
  · have := hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h)
    have := Nat.le_of_dvd h0 this; omega
  · exact h

lemma point_mem {r a k : ℕ} (hr : 2 ≤ r) (hc : Nat.Coprime a r) (h0 : 0 < k) (h1 : k < r) :
    quotientPoint r a k ∈ singularPoints (quotientLattice r a) quotientRays := by
  refine (memS' hr hc _).2 ⟨k, r - k, a * k % r, point_eq, by simp, ?_, by omega, by omega, ?_⟩
  · have := Int.emod_add_mul_ediv ((a : ℤ) * k) r
    exact ⟨-((a : ℤ) * k / r), by linarith⟩
  · exact_mod_cast modpos hc h0 h1

lemma point_nash {r a k : ℕ} (hr : 2 ≤ r) (hc : Nat.Coprime a r) (h0 : 0 < k) (h1 : k < r) :
    IsNash (quotientLattice r a) quotientRays (quotientPoint r a k) := by
  have hr0 : (0 : ℚ) < r := by positivity
  refine nash_of_le hr hc _ (point_mem hr hc h0 h1) ?_
  rw [point_eq, disc_eq hr, div_le_one hr0]
  have := Int.emod_lt_of_pos ((a : ℤ) * k) (by omega : (0 : ℤ) < r)
  have h : (k : ℤ) + (r - k) + (a * k % r : ℤ) - r ≤ r := by omega
  exact_mod_cast h

lemma le_of_cong {r : ℕ} {x y : ℤ} (hx : 0 < x) (hy : y ≤ r) (h : (r : ℤ) ∣ x - y) : y ≤ x := by
  by_contra hlt
  have := Int.le_of_dvd (by omega : 0 < y - x) (dcong ((dvd_neg).2 h) (by ring))
  omega

lemma nash_point {r a : ℕ} (hr : 2 ≤ r) (hc : Nat.Coprime a r) (w : Fin 3 → ℚ)
    (hw : IsNash (quotientLattice r a) quotientRays w) : ∃ k, 0 < k ∧ k < r ∧ quotientPoint r a k = w := by
  have hr0 : (0 : ℚ) < r := by positivity
  obtain ⟨hS, hmin⟩ := hw
  obtain ⟨X, Y, Z, rfl, h1, h2, p1, p2, p3⟩ := (memS' hr hc w).1 hS
  -- a point of class k below w
  have main : ∀ k : ℕ, 0 < k → k < r → (k : ℤ) ≤ X → (r - k : ℤ) ≤ Y → (a * k % r : ℤ) ≤ Z →
      ∃ k, 0 < k ∧ k < r ∧ quotientPoint r a k = ![(X : ℚ) / r, (Y : ℚ) / r, (Z : ℚ) / r] := by
    intro k k0 k1 l1 l2 l3
    refine ⟨k, k0, k1, hmin _ (point_mem hr hc k0 k1) ?_ ?_⟩
    · have hp := ((memS' hr hc _).1 (point_mem hr hc k0 k1))
      rw [point_eq]
      refine (memN hr _).2 ⟨X - k, Y - (r - k), Z - (a * k % r), ?_, ?_, ?_⟩
      · ext i; fin_cases i <;> simp <;> ring
      · exact dcong (dvd_sub h1 (dvd_refl (r : ℤ))) (by ring)
      · have := Int.emod_add_mul_ediv ((a : ℤ) * k) r
        have h3 := dvd_add h2 (Dvd.intro ((a : ℤ) * k / r) rfl)
        exact dcong h3 (by linear_combination -this)
    · rw [coneq, point_eq]
      have l1' : ((k : ℤ) : ℚ) ≤ X := by exact_mod_cast l1
      have l2' : ((r - k : ℤ) : ℚ) ≤ Y := by exact_mod_cast l2
      have l3' : ((a * k % r : ℤ) : ℚ) ≤ Z := by exact_mod_cast l3
      intro i; fin_cases i
      · exact sub_nonneg.2 (div_le_div_of_nonneg_right l1' hr0.le)
      · exact sub_nonneg.2 (div_le_div_of_nonneg_right l2' hr0.le)
      · exact sub_nonneg.2 (div_le_div_of_nonneg_right l3' hr0.le)
  have hrz : (0 : ℤ) < r := by omega
  by_cases hk : (r : ℤ) ∣ X
  · have hY : (r : ℤ) ∣ Y := (dvd_add_right hk).1 h1
    have hZ : (r : ℤ) ∣ Z := by simpa using dvd_add h2 (hk.mul_left (a : ℤ))
    have := Int.le_of_dvd p1 hk; have := Int.le_of_dvd p2 hY; have := Int.le_of_dvd p3 hZ
    have := Int.emod_lt_of_pos ((a : ℤ) * (1 : ℕ)) hrz
    exact main 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  · have e1 := Int.emod_nonneg X hrz.ne'
    have e2 := Int.emod_lt_of_pos X hrz
    have e3 : X % r ≠ 0 := fun h => hk (Int.dvd_of_emod_eq_zero h)
    have e4 := Int.emod_add_mul_ediv X r
    obtain ⟨k, hk'⟩ := Int.eq_ofNat_of_zero_le e1
    have d1 : (r : ℤ) ∣ X - k := ⟨X / r, by rw [← hk']; linarith⟩
    refine main k (by omega) (by omega) (le_of_cong (r := r) p1 (by omega) d1) (le_of_cong (r := r) p2 (by omega) ?_)
      (le_of_cong (r := r) p3 (Int.emod_lt_of_pos _ hrz).le ?_)
    · exact dcong (dvd_sub (dvd_sub h1 d1) (dvd_refl (r : ℤ))) (by ring)
    · have := Int.emod_add_mul_ediv ((a : ℤ) * k) r
      have h3 := dvd_add (dvd_add h2 (d1.mul_left (a : ℤ))) (Dvd.intro ((a : ℤ) * k / r) rfl)
      exact dcong h3 (by linear_combination -this)

lemma quot_part (r a : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime a r) :
      (∀ w ∈ singularPoints (quotientLattice r a) quotientRays,
        (IsNash (quotientLattice r a) quotientRays w ↔ discrepancy w ≤ 1)) ∧
      {w | IsNash (quotientLattice r a) quotientRays w} = quotientPoint r a '' Set.Ioo 0 r ∧
      {w | IsNash (quotientLattice r a) quotientRays w}.ncard = r - 1 ∧
      ∃ w, IsNash (quotientLattice r a) quotientRays w ∧ discrepancy w = 1 / r ∧
        ∀ u ∈ singularPoints (quotientLattice r a) quotientRays,
          discrepancy w ≤ discrepancy u ∧ (discrepancy u = discrepancy w → u = w) := by
  have hr0 : (0 : ℚ) < r := by positivity
  have hrz : (0 : ℤ) < r := by omega
  have hset : {w | IsNash (quotientLattice r a) quotientRays w} = quotientPoint r a '' Set.Ioo 0 r := by
    ext w; constructor
    · intro h; obtain ⟨k, h0, h1, h2⟩ := nash_point hr hc w h; exact ⟨k, ⟨h0, h1⟩, h2⟩
    · rintro ⟨k, ⟨h0, h1⟩, rfl⟩; exact point_nash hr hc h0 h1
  refine ⟨fun w hw => ⟨fun h => ?_, nash_of_le hr hc w hw⟩, hset, ?_, ?_⟩
  · obtain ⟨k, h0, h1, rfl⟩ := nash_point hr hc w h
    rw [point_eq, disc_eq hr, div_le_one hr0]
    have := Int.emod_lt_of_pos ((a : ℤ) * k) hrz
    have h : (k : ℤ) + (r - k) + (a * k % r : ℤ) - r ≤ r := by omega
    exact_mod_cast h
  · rw [hset, Set.ncard_image_of_injective]
    · rw [← Finset.coe_Ioo, Set.ncard_coe_finset]; simp
    · intro k l h
      have := congrFun h 0
      simp only [quotientPoint, Matrix.cons_val_zero] at this
      rw [div_left_inj' hr0.ne'] at this; exact_mod_cast this
  · obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
    obtain ⟨hm1, hm2⟩ := hm
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hm2
      · exact h
    have hmz : ((a : ℤ) * m % r) = 1 := by exact_mod_cast hm2
    have hd : discrepancy (quotientPoint r a m) = 1 / r := by
      rw [point_eq, disc_eq hr, hmz]; congr 1; push_cast; ring
    refine ⟨_, point_nash hr hc hm0 hm1, hd, fun u hu => ?_⟩
    obtain ⟨X, Y, Z, rfl, h1, h2, p1, p2, p3⟩ := (memS' hr hc u).1 hu
    have t := Int.le_of_dvd (by omega) h1
    rw [hd, disc_eq hr]
    constructor
    · apply div_le_div_of_nonneg_right _ hr0.le
      exact_mod_cast (by omega : (1 : ℤ) ≤ X + Y + Z - r)
    · intro h
      rw [div_left_inj' hr0.ne'] at h
      have h' : X + Y + Z - r = 1 := by exact_mod_cast h
      have hZ : Z = 1 := by omega
      subst hZ
      have h3 : (r : ℤ) ∣ a * m - 1 := by
        have := Int.emod_add_mul_ediv ((a : ℤ) * m) r
        exact ⟨(a : ℤ) * m / r, by linarith⟩
      have h4 : (r : ℤ) ∣ a * (m - X) := by
        exact dcong (dvd_add h3 h2) (by ring)
      have h5 := (Nat.isCoprime_iff_coprime.2 hc.symm).dvd_of_dvd_mul_left h4
      have h6 : (m : ℤ) - X = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h5; rw [abs_lt]; constructor <;> omega
      have hX : X = m := by omega
      subst hX
      have hY : Y = r - m := by omega
      subst hY
      rw [point_eq, hmz]

/-! the node -/

lemma memZ (w : Fin 3 → ℚ) : w ∈ nodeLattice ↔ ∃ X Y Z : ℤ, w = ![(X : ℚ), (Y : ℚ), (Z : ℚ)] := by
  constructor
  · rintro ⟨n, k, h⟩
    refine ⟨n 0, n 1, n 2, ?_⟩
    ext i; fin_cases i <;> simp [h]
  · rintro ⟨X, Y, Z, rfl⟩
    exact ⟨![X, Y, Z], 0, fun i => by fin_cases i <;> simp⟩

lemma sumn (c : Fin 4 → ℚ) : ∑ i, c i • nodeRays i = ![c 0 + c 3, c 1 + c 3, c 2 - c 3] := by
  ext i; fin_cases i <;> simp [nodeRays, Fin.sum_univ_four]
  ring

lemma conen (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxz : 0 ≤ x + z) (hyz : 0 ≤ y + z) :
    ![x, y, z] ∈ coneOver nodeRays Set.univ := by
  rcases le_total 0 z with h | h
  · refine ⟨![x, y, z, 0], ?_, by simp, ?_⟩
    · intro i; fin_cases i <;> simp [hx, hy, h]
    · rw [sumn]; simp
  · refine ⟨![x + z, y + z, 0, -z], ?_, by simp, ?_⟩
    · intro i; fin_cases i <;> simp [hxz, hyz, h]
    · rw [sumn]; simp

lemma conen' {w : Fin 3 → ℚ} (h : w ∈ coneOver nodeRays Set.univ) :
    0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 0 + w 2 ∧ 0 ≤ w 1 + w 2 := by
  obtain ⟨c, hc, -, rfl⟩ := h
  rw [sumn]
  have := hc 0; have := hc 1; have := hc 2; have := hc 3
  simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma reg_node {I : Set (Fin 4)} (h01 : 0 ∉ I ∨ 1 ∉ I) (h23 : 2 ∉ I ∨ 3 ∉ I) :
    IsRegularFace nodeLattice nodeRays I := by
  constructor
  · intro c h0 hs
    rw [sumn] at hs
    have e0 := congrFun hs 0; have e1 := congrFun hs 1; have e2 := congrFun hs 2
    simp at e0 e1 e2
    have : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
      rcases h01 with h | h <;> rcases h23 with h' | h' <;> have a := h0 _ h <;> have b := h0 _ h' <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    intro i; fin_cases i
    exacts [this.1, this.2.1, this.2.2.1, this.2.2.2]
  · rintro w hw ⟨c, hp, h0, rfl⟩
    obtain ⟨X, Y, Z, h⟩ := (memZ _).1 hw
    have hs := h
    rw [sumn] at hs
    have e0 := congrFun hs 0; have e1 := congrFun hs 1; have e2 := congrFun hs 2
    simp at e0 e1 e2
    have : ∃ n : Fin 4 → ℤ, ∀ i, c i = n i := by
      rcases h01 with h | h <;> rcases h23 with h' | h' <;> have a := h0 _ h <;> have b := h0 _ h'
      · exact ⟨![0, Y - X, 0, X], fun i => by fin_cases i <;> simp <;> linarith⟩
      · exact ⟨![0, Y, Z, 0], fun i => by fin_cases i <;> simp <;> linarith⟩
      · exact ⟨![X - Y, 0, 0, Y], fun i => by fin_cases i <;> simp <;> linarith⟩
      · exact ⟨![X, 0, Z, 0], fun i => by fin_cases i <;> simp <;> linarith⟩
    obtain ⟨n, hn⟩ := this
    have hn0 : ∀ i, 0 ≤ n i := fun i => by have := hp i; rw [hn] at this; exact_mod_cast this
    have hcast : ∀ i, (((n i).toNat : ℕ) : ℚ) = c i := fun i => by
      rw [hn]; exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg (hn0 i))
    refine ⟨fun i => (n i).toNat, fun i hi => ?_, ?_⟩
    · have := h0 i hi; rw [← hcast] at this; exact_mod_cast this
    · exact Finset.sum_congr rfl fun i _ => by rw [hcast]

lemma memSn (w : Fin 3 → ℚ) : w ∈ singularPoints nodeLattice nodeRays ↔
    ∃ X Y Z : ℤ, w = ![(X : ℚ), (Y : ℚ), (Z : ℚ)] ∧ 0 < X ∧ 0 < Y ∧ 0 < X + Z ∧ 0 < Y + Z := by
  constructor
  · rintro ⟨hw, I, ⟨l, hl⟩, hI, c, hc1, hc2, hwc⟩
    obtain ⟨X, Y, Z, rfl⟩ := (memZ w).1 hw
    have hrel : l (nodeRays 0) + l (nodeRays 1) = l (nodeRays 2) + l (nodeRays 3) := by
      rw [← map_add, ← map_add]; congr 1
      ext i; fin_cases i <;> simp [nodeRays]
    have l0 := hl 0; have l1 := hl 1; have l2 := hl 2; have l3 := hl 3
    have hall : (0 ∈ I ∧ 1 ∈ I) ∧ (2 ∈ I ∧ 3 ∈ I) := by
      by_contra hcon
      apply hI
      have : ¬ ((0 ∈ I ∧ 1 ∈ I) ∨ (2 ∈ I ∧ 3 ∈ I)) := by
        rintro (⟨a, b⟩ | ⟨a, b⟩)
        · rw [← l0.2] at a; rw [← l1.2] at b
          exact hcon ⟨⟨l0.2.1 a, l1.2.1 b⟩, l2.2.1 (by linarith [l2.1, l3.1]), l3.2.1 (by linarith [l2.1, l3.1])⟩
        · rw [← l2.2] at a; rw [← l3.2] at b
          exact hcon ⟨⟨l0.2.1 (by linarith [l0.1, l1.1]), l1.2.1 (by linarith [l0.1, l1.1])⟩, l2.2.1 a, l3.2.1 b⟩
      push Not at this
      exact reg_node (by tauto) (by tauto)
    have c0 := hc1 0 hall.1.1; have c1 := hc1 1 hall.1.2; have c2 := hc1 2 hall.2.1; have c3 := hc1 3 hall.2.2
    rw [sumn] at hwc
    have e0 := congrFun hwc 0; have e1 := congrFun hwc 1; have e2 := congrFun hwc 2
    simp at e0 e1 e2
    refine ⟨X, Y, Z, rfl, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast (by linarith : (0 : ℚ) < X)
    · exact_mod_cast (by linarith : (0 : ℚ) < Y)
    · exact_mod_cast (by linarith : (0 : ℚ) < X + Z)
    · exact_mod_cast (by linarith : (0 : ℚ) < Y + Z)
  · rintro ⟨X, Y, Z, rfl, h1, h2, h3, h4⟩
    refine ⟨(memZ _).2 ⟨X, Y, Z, rfl⟩, Set.univ, ⟨0, by simp⟩, ?_, ?_⟩
    · rintro ⟨h, -⟩
      have := h ![1, 1, -1, -1] (by simp) (by rw [sumn]; ext i; fin_cases i <;> simp) 0
      simp at this
    · have h1' : (1 : ℚ) ≤ X := by exact_mod_cast h1
      have h2' : (1 : ℚ) ≤ Y := by exact_mod_cast h2
      have h3' : (1 : ℚ) ≤ X + Z := by exact_mod_cast h3
      have h4' : (1 : ℚ) ≤ Y + Z := by exact_mod_cast h4
      have : ∃ t : ℚ, 0 < t ∧ 0 < Z + t ∧ 0 < X - t ∧ 0 < Y - t := by
        rcases le_total (0 : ℚ) Z with h | h
        · exact ⟨1 / 2, by norm_num, by linarith, by linarith, by linarith⟩
        · exact ⟨-Z + 1 / 2, by linarith, by linarith, by linarith, by linarith⟩
      obtain ⟨t, t1, t2, t3, t4⟩ := this
      refine ⟨![X - t, Y - t, Z + t, t], ?_, by simp, ?_⟩
      · intro i _; fin_cases i <;> simp <;> linarith
      · rw [sumn]; simp

lemma node_nash (w : Fin 3 → ℚ) (h : IsNash nodeLattice nodeRays w) : w = ![1, 1, 0] := by
  obtain ⟨hS, hmin⟩ := h
  obtain ⟨X, Y, Z, rfl, h1, h2, h3, h4⟩ := (memSn w).1 hS
  have h1' : (1 : ℚ) ≤ X := by exact_mod_cast h1
  have h2' : (1 : ℚ) ≤ Y := by exact_mod_cast h2
  have h3' : (1 : ℚ) ≤ X + Z := by exact_mod_cast h3
  have h4' : (1 : ℚ) ≤ Y + Z := by exact_mod_cast h4
  have e : (![(X : ℚ), (Y : ℚ), (Z : ℚ)] - ![1, 1, 0] : Fin 3 → ℚ) = ![(X : ℚ) - 1, (Y : ℚ) - 1, (Z : ℚ)] := by
    ext i; fin_cases i <;> simp
  refine (hmin ![1, 1, 0] ((memSn _).2 ⟨1, 1, 0, by simp, by norm_num⟩) ?_ ?_).symm
  · rw [e]; exact (memZ _).2 ⟨X - 1, Y - 1, Z, by simp⟩
  · rw [e]; exact conen _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)

lemma node_of_le (w : Fin 3 → ℚ) (hS : w ∈ singularPoints nodeLattice nodeRays) (hd : discrepancy w ≤ 1) :
    w = ![1, 1, 0] := by
  obtain ⟨X, Y, Z, rfl, h1, h2, h3, h4⟩ := (memSn w).1 hS
  simp [discrepancy] at hd
  have : X + Y + Z ≤ 2 := by exact_mod_cast (by linarith : (X + Y + Z : ℚ) ≤ 2)
  have hX : X = 1 := by omega
  have hY : Y = 1 := by omega
  have hZ : Z = 0 := by omega
  subst hX hY hZ; simp

lemma node_is : IsNash nodeLattice nodeRays ![1, 1, 0] := by
  refine ⟨(memSn _).2 ⟨1, 1, 0, by simp, by norm_num⟩, fun u hu _ hC => node_of_le u hu ?_⟩
  have := conen' hC
  simp [discrepancy] at this ⊢
  linarith

end NashToric

open NashToric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18243_c2.main := by
  refine ⟨quot_part, fun w hw => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · rw [node_nash w h]; simp [OMA.S_arxiv_2512_18243_c2.discrepancy]
  · rw [node_of_le w hw h]; exact node_is
  · ext w; exact ⟨node_nash w, fun h => by rw [Set.mem_singleton_iff.1 h]; exact node_is⟩
  · simp [OMA.S_arxiv_2512_18243_c2.discrepancy]
