import OMAStatements.S_mo_51182_c2

/-!
# Proof of `mo-51182-c2` (Central extensions, classical quotient rings, and direct sums of ideals)

Credit: @pankajarm; reusing the Question 1 counterexample of @Oceanswave (PR 120021) for the
first conjunct.
-/

open OMA.S_mo_51182_c2

section Helpers

private lemma part1 :
    ¬ ∀ (Q : Type) [Ring Q] (R : Subring Q) (I J : Ideal Q),
      (∀ q : Q, ∃ r ∈ R, ∃ z : Q, (∀ y : Q, z * y = y * z) ∧ q = r * z) →
      (∀ x ∈ I, ∀ y : Q, x * y ∈ I) →
      (∀ x ∈ J, ∀ y : Q, x * y ∈ J) →
      (1 : Q) ∉ I →
      (∀ a b : Q, (∀ x : Q, a * x * b ∈ I) → a ∈ I ∨ b ∈ I) →
      (∃ c : Q, (∀ y : Q, c * y = y * c) ∧ ∀ x : Q, x ∈ I ↔ ∃ q : Q, x = q * c) →
      (∀ q : Q, ∃ a ∈ I, ∃ b ∈ J, q = a + b) →
      (∀ x : Q, x ∈ I → x ∈ J → x = 0) →
      ∀ r ∈ R, ∃ a ∈ R, a ∈ I ∧ ∃ b ∈ R, b ∈ J ∧ r = a + b := by
  intro h
  let R : Subring (ZMod 2 × ZMod 2) :=
    { carrier := {q | q.1 = q.2}
      mul_mem' := fun {x y} (hx : x.1 = x.2) (hy : y.1 = y.2) => congrArg₂ (· * ·) hx hy
      one_mem' := rfl
      add_mem' := fun {x y} (hx : x.1 = x.2) (hy : y.1 = y.2) => congrArg₂ (· + ·) hx hy
      zero_mem' := rfl
      neg_mem' := fun {x} (hx : x.1 = x.2) => congrArg (-·) hx }
  let I : Ideal (ZMod 2 × ZMod 2) :=
    { carrier := {q | q.2 = 0}
      add_mem' := fun {x y} (hx : x.2 = 0) (hy : y.2 = 0) =>
        (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
      zero_mem' := rfl
      smul_mem' := fun c {x} (hx : x.2 = 0) => (congrArg (c.2 * ·) hx).trans (mul_zero c.2) }
  let J : Ideal (ZMod 2 × ZMod 2) :=
    { carrier := {q | q.1 = 0}
      add_mem' := fun {x y} (hx : x.1 = 0) (hy : y.1 = 0) =>
        (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
      zero_mem' := rfl
      smul_mem' := fun c {x} (hx : x.1 = 0) => (congrArg (c.1 * ·) hx).trans (mul_zero c.1) }
  obtain ⟨a, haR, haI, b, hbR, hbJ, h1⟩ := h (ZMod 2 × ZMod 2) R I J
    (fun q => ⟨1, rfl, q, fun y => mul_comm q y, (one_mul q).symm⟩)
    (fun x (hx : x.2 = 0) y => (congrArg (· * y.2) hx).trans (zero_mul y.2))
    (fun x (hx : x.1 = 0) y => (congrArg (· * y.1) hx).trans (zero_mul y.1))
    (by change ¬ ((1 : ZMod 2) = 0); decide)
    (fun a b hab => mul_eq_zero.mp (show a.2 * b.2 = 0 by
      have h0 : (a * 1 * b).2 = 0 := hab 1; simpa using h0))
    ⟨(1, 0), fun y => mul_comm _ y, fun x =>
      ⟨fun (hx : x.2 = 0) => ⟨x, Prod.ext (mul_one x.1).symm (hx.trans (mul_zero x.2).symm)⟩,
       fun ⟨q, hq⟩ => show x.2 = 0 by rw [hq, Prod.snd_mul, mul_zero]⟩⟩
    (fun q => ⟨(q.1, 0), rfl, (0, q.2), rfl, Prod.ext (add_zero _).symm (zero_add _).symm⟩)
    (fun _ (hxI : _ = 0) (hxJ : _ = 0) => Prod.ext hxJ hxI)
    1 rfl
  have ha0 : a = 0 := Prod.ext ((show a.1 = a.2 from haR).trans haI) haI
  have hb0 : b = 0 := Prod.ext hbJ ((show b.1 = b.2 from hbR).symm.trans hbJ)
  rw [ha0, hb0, add_zero] at h1
  exact absurd (congrArg Prod.fst h1) (by decide)

private lemma part2 :
    ¬ ∀ (Q : Type) [Ring Q] (R : Subring Q) (I J : Ideal Q),
      (∀ q : Q, ∃ r ∈ R, ∃ z : Q, (∀ y : Q, z * y = y * z) ∧ q = r * z) →
      IsClassicalLeftQuotientRing R →
      IsClassicalRightQuotientRing R →
      (∀ x ∈ I, ∀ y : Q, x * y ∈ I) →
      (∀ x ∈ J, ∀ y : Q, x * y ∈ J) →
      (1 : Q) ∉ I →
      (∀ a b : Q, (∀ x : Q, a * x * b ∈ I) → a ∈ I ∨ b ∈ I) →
      (∃ c : Q, (∀ y : Q, c * y = y * c) ∧ ∀ x : Q, x ∈ I ↔ ∃ q : Q, x = q * c) →
      (∀ q : Q, ∃ a ∈ I, ∃ b ∈ J, q = a + b) →
      (∀ x : Q, x ∈ I → x ∈ J → x = 0) →
      ∀ r ∈ R, ∃ a ∈ R, a ∈ I ∧ ∃ b ∈ R, b ∈ J ∧ r = a + b := by
  intro h
  let R : Subring (ℚ × ℚ) :=
    { carrier := {q | ∃ a b : ℤ, q = ((a : ℚ), (b : ℚ)) ∧ (2 : ℤ) ∣ (a - b)}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl, h₁⟩ ⟨a₂, b₂, rfl, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, by ext <;> simp, ?_⟩
        have heq : a₁ * a₂ - b₁ * b₂ = (a₁ - b₁) * a₂ + b₁ * (a₂ - b₂) := by ring
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_left h₁ a₂) (dvd_mul_of_dvd_right h₂ b₁)
      one_mem' := ⟨1, 1, by ext <;> simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl, h₁⟩ ⟨a₂, b₂, rfl, h₂⟩
        refine ⟨a₁ + a₂, b₁ + b₂, by ext <;> simp, ?_⟩
        have heq : (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) := by ring
        rw [heq]
        exact dvd_add h₁ h₂
      zero_mem' := ⟨0, 0, by ext <;> simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, rfl, h₁⟩
        refine ⟨-a, -b, by ext <;> simp, ?_⟩
        have heq : -a - -b = -(a - b) := by ring
        rw [heq]
        exact dvd_neg.mpr h₁ }
  let I : Ideal (ℚ × ℚ) :=
    { carrier := {q | q.2 = 0}
      add_mem' := fun {x y} (hx : x.2 = 0) (hy : y.2 = 0) =>
        (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
      zero_mem' := rfl
      smul_mem' := fun c {x} (hx : x.2 = 0) => (congrArg (c.2 * ·) hx).trans (mul_zero c.2) }
  let J : Ideal (ℚ × ℚ) :=
    { carrier := {q | q.1 = 0}
      add_mem' := fun {x y} (hx : x.1 = 0) (hy : y.1 = 0) =>
        (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
      zero_mem' := rfl
      smul_mem' := fun c {x} (hx : x.1 = 0) => (congrArg (c.1 * ·) hx).trans (mul_zero c.1) }
  have hreg_unit : ∀ s : ℚ × ℚ, IsRegularIn R s → IsUnit s := by
    rintro s ⟨⟨a, b, rfl, _⟩, hreg⟩
    have ha0 : (a : ℚ) ≠ 0 := by
      intro ha
      have h20 : ((2 : ℚ), (0 : ℚ)) ∈ R := ⟨2, 0, by ext <;> simp, by norm_num⟩
      have hmul : ((a : ℚ), (b : ℚ)) * ((2 : ℚ), (0 : ℚ)) = 0 := by
        ext <;> simp [ha]
      have h0 := (hreg _ h20).1 hmul
      have h2 : (2 : ℚ) = 0 := congrArg Prod.fst h0
      norm_num at h2
    have hb0 : (b : ℚ) ≠ 0 := by
      intro hb
      have h02 : ((0 : ℚ), (2 : ℚ)) ∈ R := ⟨0, 2, by ext <;> simp, by norm_num⟩
      have hmul : ((a : ℚ), (b : ℚ)) * ((0 : ℚ), (2 : ℚ)) = 0 := by
        ext <;> simp [hb]
      have h0 := (hreg _ h02).1 hmul
      have h2 : (2 : ℚ) = 0 := congrArg Prod.snd h0
      norm_num at h2
    exact ⟨⟨((a : ℚ), (b : ℚ)), ((a : ℚ)⁻¹, (b : ℚ)⁻¹),
      by ext <;> simp [mul_inv_cancel₀ ha0, mul_inv_cancel₀ hb0],
      by ext <;> simp [inv_mul_cancel₀ ha0, inv_mul_cancel₀ hb0]⟩, rfl⟩
  have hfrac : ∀ q : ℚ × ℚ, ∃ s : ℚ × ℚ, IsRegularIn R s ∧
      ∃ u : (ℚ × ℚ)ˣ, (u : ℚ × ℚ) = s ∧
      ∃ r ∈ R, q = ((u⁻¹ : (ℚ × ℚ)ˣ) : ℚ × ℚ) * r ∧ q = r * ((u⁻¹ : (ℚ × ℚ)ˣ) : ℚ × ℚ) := by
    rintro ⟨x, y⟩
    let d : ℤ := 2 * (x.den : ℤ) * (y.den : ℤ)
    have hd_ne : (d : ℚ) ≠ 0 := by
      have hxden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
      have hyden : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
      dsimp only [d]
      push_cast
      exact mul_ne_zero (mul_ne_zero (by norm_num) hxden) hyden
    let s : ℚ × ℚ := ((d : ℚ), (d : ℚ))
    have hs_mem : s ∈ R := ⟨d, d, rfl, by simp⟩
    have hs_reg : IsRegularIn R s := by
      refine ⟨hs_mem, fun r _ => ⟨fun hsr => ?_, fun hrs => ?_⟩⟩
      · ext
        · exact (mul_eq_zero.mp (congrArg Prod.fst hsr)).resolve_left hd_ne
        · exact (mul_eq_zero.mp (congrArg Prod.snd hsr)).resolve_left hd_ne
      · ext
        · exact (mul_eq_zero.mp (congrArg Prod.fst hrs)).resolve_right hd_ne
        · exact (mul_eq_zero.mp (congrArg Prod.snd hrs)).resolve_right hd_ne
    let u : (ℚ × ℚ)ˣ :=
      ⟨s, ((d : ℚ)⁻¹, (d : ℚ)⁻¹),
        by ext <;> simp [s, mul_inv_cancel₀ hd_ne],
        by ext <;> simp [s, inv_mul_cancel₀ hd_ne]⟩
    let rx : ℤ := 2 * x.num * (y.den : ℤ)
    let ry : ℤ := 2 * y.num * (x.den : ℤ)
    let r : ℚ × ℚ := ((rx : ℚ), (ry : ℚ))
    have hr_mem : r ∈ R := by
      refine ⟨rx, ry, rfl, ?_⟩
      refine ⟨x.num * (y.den : ℤ) - y.num * (x.den : ℤ), ?_⟩
      dsimp only [rx, ry]
      ring
    have hmul_eq : s * (x, y) = r := by
      ext
      · change (d : ℚ) * x = (rx : ℚ)
        dsimp only [d, rx]
        push_cast
        have hx : (x.den : ℚ) * x = (x.num : ℚ) := by
          have := Rat.mul_den_eq_num x
          linarith
        calc
          2 * (x.den : ℚ) * (y.den : ℚ) * x = 2 * ((x.den : ℚ) * x) * (y.den : ℚ) := by ring
          _ = 2 * (x.num : ℚ) * (y.den : ℚ) := by rw [hx]
      · change (d : ℚ) * y = (ry : ℚ)
        dsimp only [d, ry]
        push_cast
        have hy : (y.den : ℚ) * y = (y.num : ℚ) := by
          have := Rat.mul_den_eq_num y
          linarith
        calc
          2 * (x.den : ℚ) * (y.den : ℚ) * y = 2 * ((y.den : ℚ) * y) * (x.den : ℚ) := by ring
          _ = 2 * (y.num : ℚ) * (x.den : ℚ) := by rw [hy]
    have hq_left : (x, y) = ((u⁻¹ : (ℚ × ℚ)ˣ) : ℚ × ℚ) * r := by
      rw [← hmul_eq]
      change (x, y) = ((u⁻¹ : (ℚ × ℚ)ˣ) : ℚ × ℚ) * ((u : ℚ × ℚ) * (x, y))
      rw [← mul_assoc]
      have hu : ((u⁻¹ : (ℚ × ℚ)ˣ) : ℚ × ℚ) * (u : ℚ × ℚ) = 1 := Units.inv_mul u
      rw [hu, one_mul]
    exact ⟨s, hs_reg, u, rfl, r, hr_mem, hq_left, hq_left.trans (mul_comm _ _)⟩
  have hleftQ : IsClassicalLeftQuotientRing R :=
    ⟨hreg_unit, fun q => by
      obtain ⟨s, hs, u, hu, r, hr, hql, _⟩ := hfrac q
      exact ⟨s, hs, u, hu, r, hr, hql⟩⟩
  have hrightQ : IsClassicalRightQuotientRing R :=
    ⟨hreg_unit, fun q => by
      obtain ⟨s, hs, u, hu, r, hr, _, hqr⟩ := hfrac q
      exact ⟨s, hs, u, hu, r, hr, hqr⟩⟩
  obtain ⟨a, haR, haI, b, hbR, hbJ, h1⟩ := h (ℚ × ℚ) R I J
    (fun q => ⟨1, R.one_mem, q, fun y => mul_comm q y, (one_mul q).symm⟩)
    hleftQ
    hrightQ
    (fun x (hx : x.2 = 0) y => (congrArg (· * y.2) hx).trans (zero_mul y.2))
    (fun x (hx : x.1 = 0) y => (congrArg (· * y.1) hx).trans (zero_mul y.1))
    (by change ¬ ((1 : ℚ) = 0); norm_num)
    (fun a b hab => mul_eq_zero.mp (show a.2 * b.2 = 0 by
      have h0 : (a * 1 * b).2 = 0 := hab 1; simpa using h0))
    ⟨(1, 0), fun y => mul_comm _ y, fun x =>
      ⟨fun (hx : x.2 = 0) => ⟨x, Prod.ext (mul_one x.1).symm (hx.trans (mul_zero x.2).symm)⟩,
       fun ⟨q, hq⟩ => show x.2 = 0 by rw [hq, Prod.snd_mul, mul_zero]⟩⟩
    (fun q => ⟨(q.1, 0), rfl, (0, q.2), rfl, Prod.ext (add_zero _).symm (zero_add _).symm⟩)
    (fun _ (hxI : _ = 0) (hxJ : _ = 0) => Prod.ext hxJ hxI)
    1 R.one_mem
  obtain ⟨m, n, rfl, h2mn⟩ := haR
  have hn0 : n = 0 := by
    have hnq : (n : ℚ) = 0 := haI
    exact_mod_cast hnq
  have hm1 : m = 1 := by
    have hfst : (1 : ℚ) = (m : ℚ) + b.1 := congrArg Prod.fst h1
    have hb1 : b.1 = 0 := hbJ
    rw [hb1, add_zero] at hfst
    exact_mod_cast hfst.symm
  rw [hm1, hn0, sub_zero] at h2mn
  norm_num at h2mn

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_51182_c2.main :=
  ⟨part1, part2⟩
