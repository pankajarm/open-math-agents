import OMAStatements.S_arxiv_2610_06521_c2
import Mathlib

namespace KleinSeven

open OMA.S_arxiv_2610_06521_c2

lemma both_odd (a b : ℤ) : ((Fns (2 * a + 1) (2 * b + 1) : ℤ) : ZMod 16) = 8 := by
  have h : ∀ a b : ZMod 16, (2 * a + 1) ^ 3 - 7 * (2 * a + 1) ^ 2 * (2 * b + 1) +
      7 * (2 * a + 1) * (2 * b + 1) ^ 2 + 7 * (2 * b + 1) ^ 3 = 8 := by decide +kernel
  simpa [Fns] using h a b

lemma ns_eq (x y : ℤ) : Fns x y = Fsp (x - 5 * y) (-2 * y) := by
  unfold Fns Fsp; ring

/-- the order three symmetry -/
lemma sp_rot (x y : ℤ) : Fsp (-2 * x + 3 * y) (-x + y) = Fsp x y := by
  unfold Fsp; ring

lemma sp_rot' (x y : ℤ) : Fsp (x - 3 * y) (x - 2 * y) = Fsp x y := by
  unfold Fsp; ring

lemma cop_two {a b : ℤ} (h : IsCoprime a b) (ha : Odd a) : IsCoprime a (-2 * b) := by
  have h2 : IsCoprime a (-2) := by
    obtain ⟨k, hk⟩ := ha
    exact ⟨1, k, by rw [hk]; ring⟩
  exact h2.mul_right h

/-- a coprime solution of the first non-split equation gives one of the split equation -/
lemma ns7_to_sp {x y w : ℤ} (h : IsCoprime x y) (e : Fns x y = 7 * w ^ 7) :
    IsCoprime (x - 5 * y) (-2 * y) ∧ Fsp (x - 5 * y) (-2 * y) = 7 * w ^ 7 := by
  refine ⟨?_, by rw [← ns_eq, e]⟩
  have hc : IsCoprime (x - 5 * y) y := by
    obtain ⟨u, v, huv⟩ := h
    exact ⟨u, v + 5 * u, by linear_combination huv⟩
  refine cop_two hc ?_
  rcases Int.even_or_odd x with hx | hx <;> rcases Int.even_or_odd y with hy | hy
  · exfalso
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    obtain ⟨u, v, huv⟩ := h
    have : 2 * (u * a + v * b) = 1 := by rw [← huv, ha, hb]; ring
    omega
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a - 5 * b - 3, by omega⟩
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a - 5 * b, by omega⟩
  · exfalso
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have h1 := both_odd a b
    rw [← ha, ← hb, e] at h1
    have h2 : ∀ w : ZMod 16, 7 * w ^ 7 ≠ 8 := by decide +kernel
    exact h2 w (by exact_mod_cast h1)

lemma ns56_to_sp {x y w : ℤ} (h : IsCoprime x y) (e : Fns x y = 56 * w ^ 7) :
    ∃ X : ℤ, x = 2 * X + 5 * y ∧ IsCoprime X (-y) ∧ Fsp X (-y) = 7 * w ^ 7 := by
  have hX : ∃ X : ℤ, x = 2 * X + 5 * y := by
    have h2 : ∀ x y : ZMod 2, x ^ 3 - 7 * x ^ 2 * y + 7 * x * y ^ 2 + 7 * y ^ 3 = 0 →
        x - 5 * y = 0 := by decide
    have h3 : ((Fns x y : ℤ) : ZMod 2) = 0 := by
      rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨28 * w ^ 7, by push_cast; ring⟩
    have h4 := h2 x y (by simpa [Fns] using h3)
    have h5 : (((x - 5 * y : ℤ)) : ZMod 2) = 0 := by push_cast; exact h4
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h5
    obtain ⟨X, hX⟩ := h5
    exact ⟨X, by push_cast at hX; omega⟩
  obtain ⟨X, hX⟩ := hX
  refine ⟨X, hX, ?_, ?_⟩
  · obtain ⟨u, v, huv⟩ := h
    exact ⟨2 * u, -(5 * u + v), by rw [hX] at huv; linear_combination huv⟩
  · rw [ns_eq] at e
    have h8 : Fsp (x - 5 * y) (-2 * y) = 8 * Fsp X (-y) := by
      rw [hX]; unfold Fsp; ring
    rw [h8] at e
    linarith

lemma sp_to_ns7 {x y w : ℤ} (h : IsCoprime x (2 * y)) (e : Fsp x (2 * y) = 7 * w ^ 7) :
    IsCoprime (x - 5 * y) (-y) ∧ Fns (x - 5 * y) (-y) = 7 * w ^ 7 := by
  constructor
  · obtain ⟨u, v, huv⟩ := h
    exact ⟨u, -(2 * v + 5 * u), by linear_combination huv⟩
  · rw [ns_eq, ← e]; congr 1 <;> ring

lemma sp_to_ns56 {x y w : ℤ} (h : IsCoprime x y) (hy : Odd y) (e : Fsp x y = 7 * w ^ 7) :
    IsCoprime (2 * x - 5 * y) (-y) ∧ Fns (2 * x - 5 * y) (-y) = 56 * w ^ 7 := by
  constructor
  · obtain ⟨u, v, huv⟩ := (cop_two h.symm hy).symm
    exact ⟨-u, -(v - 5 * u), by linear_combination huv⟩
  · have : Fns (2 * x - 5 * y) (-y) = 8 * Fsp x y := by unfold Fns Fsp; ring
    rw [this, e]; ring

lemma rot_cop {x y : ℤ} (h : IsCoprime x y) : IsCoprime (-2 * x + 3 * y) (-x + y) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, -3 * u - 2 * v, by linear_combination huv⟩

lemma rot_cop' {x y : ℤ} (h : IsCoprime x y) : IsCoprime (x - 3 * y) (x - 2 * y) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨-2 * u - v, 3 * u + v, by linear_combination huv⟩

lemma table_sp {x y w : ℤ} (h : (x, y, w) ∈ tableSp7) :
    IsCoprime x y ∧ Fsp x y = 7 * w ^ 7 := by
  simp only [tableSp7, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  exact ⟨by rw [Int.isCoprime_iff_gcd_eq_one]; decide, by norm_num [Fsp]⟩

lemma table_ns7 {x y w : ℤ} (h : (x, y, w) ∈ tableNs7) :
    IsCoprime x y ∧ Fns x y = 7 * w ^ 7 := by
  simp only [tableNs7, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  exact ⟨by rw [Int.isCoprime_iff_gcd_eq_one]; decide, by norm_num [Fns]⟩

lemma table_ns56 {x y w : ℤ} (h : (x, y, w) ∈ tableNs56) :
    IsCoprime x y ∧ Fns x y = 56 * w ^ 7 := by
  simp only [tableNs56, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  exact ⟨by rw [Int.isCoprime_iff_gcd_eq_one]; decide, by norm_num [Fns]⟩

lemma mem_sp {x y w : ℤ} : (x, y, w) ∈ tableSp7 ↔ (x = 1 ∧ y = -1 ∧ w = 1) ∨
    (x = -1 ∧ y = 1 ∧ w = -1) ∨ (x = 5 ∧ y = 2 ∧ w = -1) ∨ (x = -5 ∧ y = -2 ∧ w = 1) ∨
    (x = 4 ∧ y = 3 ∧ w = 1) ∨ (x = -4 ∧ y = -3 ∧ w = -1) := by
  simp only [tableSp7, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]

lemma mem_ns7 {x y w : ℤ} : (x, y, w) ∈ tableNs7 ↔ (x = 0 ∧ y = 1 ∧ w = 1) ∨
    (x = 0 ∧ y = -1 ∧ w = -1) := by
  simp only [tableNs7, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]

lemma mem_ns56 {x y w : ℤ} : (x, y, w) ∈ tableNs56 ↔ (x = 7 ∧ y = 1 ∧ w = 1) ∨
    (x = -7 ∧ y = -1 ∧ w = -1) ∨ (x = 7 ∧ y = 3 ∧ w = -1) ∨ (x = -7 ∧ y = -3 ∧ w = 1) := by
  simp only [tableNs56, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]

lemma not_both_even {x y : ℤ} (h : IsCoprime x y) (hx : Even x) (hy : Even y) : False := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨u, v, huv⟩ := h
  have : 2 * (u * a + v * b) = 1 := by rw [← huv, ha, hb]; ring
  omega

lemma sp_of_ns7 (H : Complete Fsp 7 tableSp7) : Complete Fns 7 tableNs7 := by
  intro x y w
  refine ⟨fun ⟨h, e⟩ => ?_, table_ns7⟩
  have h1 := mem_sp.1 ((H _ _ _).1 (ns7_to_sp h e))
  rw [mem_ns7]
  rcases h1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> first
      | exact Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr ⟨by omega, by omega, by omega⟩
      | (exfalso; omega)

lemma key7 (H : Complete Fns 7 tableNs7) {X Y w : ℤ} (h : IsCoprime X Y)
    (e : Fsp X Y = 7 * w ^ 7) (hY : Even Y) :
    (X = -5 ∧ Y = -2 ∧ w = 1) ∨ (X = 5 ∧ Y = 2 ∧ w = -1) := by
  obtain ⟨Z, hZ⟩ := hY
  have hZ' : Y = 2 * Z := by omega
  subst hZ'
  rcases mem_ns7.1 ((H _ _ _).1 (sp_to_ns7 h e)) with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> first
      | exact Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr ⟨by omega, by omega, by omega⟩
      | (exfalso; omega)

lemma ns7_of_sp (H : Complete Fns 7 tableNs7) : Complete Fsp 7 tableSp7 := by
  intro x y w
  refine ⟨fun ⟨h, e⟩ => ?_, table_sp⟩
  rw [mem_sp]
  rcases Int.even_or_odd y with hy | hy
  · rcases key7 H h e hy with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> first
      | exact Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
      | (exfalso; omega)
  · rcases Int.even_or_odd x with hx | hx
    · rcases key7 H (rot_cop' h) (by rw [sp_rot', e]) (hx.sub (even_two_mul y)) with
        ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> first
            | exact Or.inl ⟨by omega, by omega, by omega⟩
            | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
            | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
            | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
            | (exfalso; omega)
    · rcases key7 H (rot_cop h) (by rw [sp_rot, e]) (hx.neg.add_odd hy) with
        ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> first
            | exact Or.inl ⟨by omega, by omega, by omega⟩
            | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
            | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
            | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
            | (exfalso; omega)

lemma sp_of_ns56 (H : Complete Fsp 7 tableSp7) : Complete Fns 56 tableNs56 := by
  intro x y w
  refine ⟨fun ⟨h, e⟩ => ?_, table_ns56⟩
  obtain ⟨X, hX, h1, h2⟩ := ns56_to_sp h e
  have hodd : Odd y := by
    by_contra hy
    rw [Int.not_odd_iff_even] at hy
    refine not_both_even h ?_ hy
    rw [hX]
    exact (even_two_mul X).add (hy.mul_left 5)
  obtain ⟨b, hb⟩ := hodd
  have h1 := mem_sp.1 ((H _ _ _).1 ⟨h1, h2⟩)
  rw [mem_ns56]
  clear h2 e h
  rcases h1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> first
      | exact Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
      | (exfalso; omega)

lemma key56 (H : Complete Fns 56 tableNs56) {X Y w : ℤ} (h : IsCoprime X Y)
    (e : Fsp X Y = 7 * w ^ 7) (hY : Odd Y) : (X, Y, w) ∈ tableSp7 := by
  rw [mem_sp]
  have h1 := mem_ns56.1 ((H _ _ _).1 (sp_to_ns56 h hY e))
  clear e
  rcases h1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> first
      | exact Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
      | (exfalso; omega)

lemma ns56_of_sp (H : Complete Fns 56 tableNs56) : Complete Fsp 7 tableSp7 := by
  intro x y w
  refine ⟨fun ⟨h, e⟩ => ?_, table_sp⟩
  rcases Int.even_or_odd y with hy | hy
  · have hx : Odd x := by
      by_contra hx
      rw [Int.not_odd_iff_even] at hx
      exact not_both_even h hx hy
    have h1 := mem_sp.1 (key56 H (rot_cop h) (by rw [sp_rot, e]) (hx.neg.add_even hy))
    rw [mem_sp]
    clear e
    rcases h1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> first
        | exact Or.inl ⟨by omega, by omega, by omega⟩
        | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
        | (exfalso; omega)
  · exact key56 H h e hy

lemma ne_seven {x y w : ℤ} (h : IsCoprime x y) (e : Fsp x y = 7 * w ^ 7) :
    ¬ (7 : ℤ) ∣ w := by
  rintro ⟨v, rfl⟩
  have h1 : ∀ x y : ZMod 7, x ^ 3 - 4 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 = 0 → x + y = 0 := by
    decide +kernel
  have h2 : ((Fsp x y : ℤ) : ZMod 7) = 0 := by
    rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨_, rfl⟩
  have h3 : ((x + y : ℤ) : ZMod 7) = 0 := by
    push_cast; exact h1 x y (by simpa [Fsp] using h2)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
  obtain ⟨a, ha⟩ := h3
  have hx : x = 7 * a - y := by push_cast at ha; omega
  have h5 : (7 : ℤ) ∣ y ^ 3 := by
    have h6 : 7 * y ^ 3 = 49 * (7 * a ^ 3 - 7 * a ^ 2 * y + 2 * a * y ^ 2 - 7 ^ 6 * v ^ 7) := by
      rw [hx] at e
      unfold Fsp at e
      linear_combination -e
    exact ⟨7 * a ^ 3 - 7 * a ^ 2 * y + 2 * a * y ^ 2 - 7 ^ 6 * v ^ 7, by linarith [h6]⟩
  have h7 : (7 : ℤ) ∣ y := Int.Prime.dvd_pow' (by norm_num) h5
  have h8 : (7 : ℤ) ∣ x := by rw [hx]; exact dvd_sub (dvd_mul_right _ _) h7
  have := h.isUnit_of_dvd' h8 h7
  rw [Int.isUnit_iff] at this
  omega

lemma sp_prime {x y w : ℤ} (h : IsCoprime x y) (e : Fsp x y = 7 * w ^ 7) (q : ℕ)
    (hq : q.Prime) (hw : (q : ℤ) ∣ w) : q % 7 = 1 ∨ q % 7 = 6 := by
  have hq7 : q ≠ 7 := by rintro rfl; exact ne_seven h e hw
  have : Fact q.Prime := ⟨hq⟩
  have hF : (x : ZMod q) ^ 3 - 4 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 = 0 := by
    have : ((Fsp x y : ℤ) : ZMod q) = 0 := by
      rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (hw.trans (dvd_pow_self w (by norm_num))).mul_left 7
    simpa [Fsp] using this
  have hy : (y : ZMod q) ≠ 0 := by
    intro hy
    rw [hy] at hF
    have hx : (x : ZMod q) = 0 := by
      have : (x : ZMod q) ^ 3 = 0 := by linear_combination hF
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
    have := h.isUnit_of_dvd' hx hy
    rw [Int.isUnit_iff] at this
    have := hq.two_le
    omega
  obtain ⟨s, hs⟩ : ∃ s : ZMod q, s ^ 3 + s ^ 2 - 2 * s - 1 = 0 := by
    refine ⟨1 - x / y, ?_⟩
    field_simp
    linear_combination -hF
  let K := AlgebraicClosure (ZMod q)
  have : CharP K q := charP_of_injective_algebraMap (algebraMap (ZMod q) K).injective q
  set S : K := algebraMap (ZMod q) K s with hS
  have hS3 : S ^ 3 + S ^ 2 - 2 * S - 1 = 0 := by
    have := congrArg (algebraMap (ZMod q) K) hs
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_zero] using this
  have hSq : S ^ q = S := by rw [hS, ← map_pow, ZMod.pow_card]
  obtain ⟨z, hz⟩ : ∃ z : K, z ^ 2 - S * z + 1 = 0 := by
    have hd : (Polynomial.X ^ 2 - Polynomial.C S * Polynomial.X + 1 : Polynomial K).degree = 2 := by
      compute_degree!
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 2 - Polynomial.C S * Polynomial.X + 1 : Polynomial K) (by rw [hd]; norm_num)
    exact ⟨z, by simpa [Polynomial.IsRoot] using hz⟩
  have hsz : S * z = z ^ 2 + 1 := by linear_combination -hz
  have h6 : z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    have h1 : z ^ 3 * (S ^ 3 + S ^ 2 - 2 * S - 1) =
        (S * z) ^ 3 + (S * z) ^ 2 * z - 2 * (S * z) * z ^ 2 - z ^ 3 := by ring
    rw [hS3, hsz] at h1
    linear_combination -h1
  have hz7 : z ^ 7 = 1 := by linear_combination (z - 1) * h6
  have hz1 : z ≠ 1 := by
    intro h1
    rw [h1] at h6
    have : ((7 : ℕ) : K) = 0 := by push_cast; linear_combination h6
    rw [CharP.cast_eq_zero_iff K q] at this
    exact hq7 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 this)
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hord : orderOf z = 7 := orderOf_eq_prime hz7 hz1
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz7
  have hfr : (z ^ q) ^ 2 - S * z ^ q + 1 = 0 := by
    have h1 := congrArg (fun t => t ^ q) hz
    have hx : ExpChar K q := ExpChar.prime hq
    simp only [add_pow_expChar, sub_pow_expChar, mul_pow, hSq, one_pow, zero_pow hq.ne_zero] at h1
    rw [← pow_mul, mul_comm q 2, pow_mul]
    exact h1
  have hprod : (z ^ q - z) * (z ^ q * z - 1) = 0 := by
    linear_combination z * hfr - z ^ q * hz
  have hpos := hq.two_le
  rcases mul_eq_zero.1 hprod with h1 | h1
  · left
    have h2 : z ^ (q - 1) = 1 := by
      have : z ^ (q - 1) * z = 1 * z := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul]; exact sub_eq_zero.1 h1
      exact mul_right_cancel₀ hz0 this
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hord] at this
    omega
  · right
    have h2 : z ^ (q + 1) = 1 := by rw [pow_succ]; exact sub_eq_zero.1 h1
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hord] at this
    omega

end KleinSeven

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06521_c2.main := by
  refine ⟨⟨⟨KleinSeven.sp_of_ns7, KleinSeven.ns7_of_sp⟩,
    ⟨KleinSeven.sp_of_ns56, KleinSeven.ns56_of_sp⟩⟩, ?_⟩
  intro x y w h e q hq hw
  rcases e with e | e | e
  · obtain ⟨h1, h2⟩ := KleinSeven.ns7_to_sp h e
    exact KleinSeven.sp_prime h1 h2 q hq hw
  · obtain ⟨X, -, h1, h2⟩ := KleinSeven.ns56_to_sp h e
    exact KleinSeven.sp_prime h1 h2 q hq hw
  · exact KleinSeven.sp_prime h e q hq hw
