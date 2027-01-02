import OMAStatements.S_mo_236445_c2
import Mathlib

namespace W236445

open DihedralGroup QuaternionGroup Filter OMA.S_mo_236445_c2

abbrev L := DihedralGroup 0 × Multiplicative (ZMod 4)

def good : L → Prop
  | (r _, k) => Multiplicative.toAdd k = 0 ∨ Multiplicative.toAdd k = 2
  | (sr _, k) => Multiplicative.toAdd k = 1 ∨ Multiplicative.toAdd k = 3

def cz (n : ℕ) : ZMod 0 →+* ZMod n := Int.castRingHom (ZMod n)

noncomputable def fQ (n : ℕ) : L → QuaternionGroup n
  | (r m, k) => a (cz (2 * n) m + if Multiplicative.toAdd k = 2 then (n : ZMod (2 * n)) else 0)
  | (sr m, k) => xa (cz (2 * n) m - if Multiplicative.toAdd k = 3 then (n : ZMod (2 * n)) else 0)

lemma hn (n : ℕ) : (n : ZMod (2 * n)) + n = 0 := by
  have : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self _
  push_cast at this
  linear_combination this

lemma z4cases (t : ZMod 4) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  revert t; decide

lemma z12 : (1 + 2 : ZMod 4) = 3 := by decide
lemma z13 : (1 + 3 : ZMod 4) = 0 := by decide
lemma zm1 : (-1 : ZMod 4) = 3 := by decide
lemma zm12 : (-1 + 2 : ZMod 4) = 1 := by decide
lemma zm13 : (-1 + 3 : ZMod 4) = 2 := by decide
lemma z3p1 : (3 + 1 : ZMod 4) = 0 := by decide
lemma z2p1 : (2 + 1 : ZMod 4) = 3 := by decide
lemma z11 : (1 + 1 : ZMod 4) = 2 := by decide
lemma z3p2 : (3 + 2 : ZMod 4) = 1 := by decide
lemma z3p3 : (3 + 3 : ZMod 4) = 2 := by decide
lemma z01 : (0 : ZMod 4) ≠ 1 := by decide
lemma z02 : (0 : ZMod 4) ≠ 2 := by decide
lemma z03 : (0 : ZMod 4) ≠ 3 := by decide
lemma z10 : (1 : ZMod 4) ≠ 0 := by decide
lemma z12n : (1 : ZMod 4) ≠ 2 := by decide
lemma z13n : (1 : ZMod 4) ≠ 3 := by decide
lemma z20 : (2 : ZMod 4) ≠ 0 := by decide
lemma z21 : (2 : ZMod 4) ≠ 1 := by decide
lemma z23 : (2 : ZMod 4) ≠ 3 := by decide
lemma z30 : (3 : ZMod 4) ≠ 0 := by decide
lemma z31 : (3 : ZMod 4) ≠ 1 := by decide
lemma z32 : (3 : ZMod 4) ≠ 2 := by decide

lemma qinv_a (n : ℕ) (i : ZMod (2 * n)) : (a i : QuaternionGroup n)⁻¹ = a (-i) := rfl

lemma qinv_xa (n : ℕ) (i : ZMod (2 * n)) : (xa i : QuaternionGroup n)⁻¹ = xa ((n : ZMod (2 * n)) + i) := rfl

lemma stepQ (n : ℕ) (g : L) (q : QuaternionGroup n)
    (hg : g = (r 1, 1) ∧ q = a 1 ∨
      g = (r 1, 1)⁻¹ ∧ q = (a 1)⁻¹ ∨
      g = (sr 0, Multiplicative.ofAdd 1) ∧ q = xa 0 ∨
      g = (sr 0, Multiplicative.ofAdd 1)⁻¹ ∧ q = (xa 0)⁻¹)
    (d : DihedralGroup 0) (t : ZMod 4) (hp : good (d, Multiplicative.ofAdd t)) :
    good (g * (d, Multiplicative.ofAdd t)) ∧
      fQ n (g * (d, Multiplicative.ofAdd t)) = q * fQ n (d, Multiplicative.ofAdd t) := by
  have h2 := hn n
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rcases d with m | m
    all_goals
      rcases z4cases t with rfl | rfl | rfl | rfl <;> simp [good, z11, z3p2, z3p3, z12, z13, zm1, zm12, zm13, z3p1, z2p1, z01, z02, z03, z10, z12n, z13n, z20, z21, z23, z30, z31, z32] at hp <;>
      simp [z11, z3p2, z3p3, z12, z13, zm1, zm12, zm13, z3p1, z2p1, z01, z02, z03, z10, z12n, z13n, z20, z21, z23, z30, z31, z32, qinv_a, qinv_xa, good, fQ, Prod.inv_mk, ← ofAdd_add, ← ofAdd_neg, r_mul_r, r_mul_sr, sr_mul_r,
        sr_mul_sr, inv_r, inv_sr, a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa, map_add, map_sub,
        map_neg, map_one, map_zero] <;>
      first
        | decide
        | ring1
        | linear_combination h2
        | linear_combination -h2
        | linear_combination 2 * h2
        | linear_combination -2 * h2


def gS (N : ℕ) : L → DihedralGroup N × Multiplicative (ZMod 4)
  | (r m, k) => (r (cz N m), k)
  | (sr m, k) => (sr (cz N m), k)

lemma stepS (N : ℕ) (g : L) (q : DihedralGroup N × Multiplicative (ZMod 4))
    (hg : g = (r 1, 1) ∧ q = (r 1, 1) ∨
      g = (r 1, 1)⁻¹ ∧ q = (r 1, 1)⁻¹ ∨
      g = (sr 0, Multiplicative.ofAdd 1) ∧ q = (sr 0, Multiplicative.ofAdd 1) ∨
      g = (sr 0, Multiplicative.ofAdd 1)⁻¹ ∧ q = (sr 0, Multiplicative.ofAdd 1)⁻¹)
    (p : L) : gS N (g * p) = q * gS N p := by
  obtain ⟨d, k⟩ := p
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases d with m | m <;>
    simp [gS, Prod.inv_mk, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, inv_r, inv_sr, map_add, map_sub,
      map_neg, map_one] <;> ring1

lemma pure_eq (x : Fin 2) : (pure x : FreeGroup (Fin 2)) = FreeGroup.of x := rfl

/-- The quaternion marking for a general `n`. -/
noncomputable def qM (n : ℕ) : FreeGroup (Fin 2) →* QuaternionGroup n :=
  FreeGroup.lift ![a 1, xa 0]

lemma keyQ (n : ℕ) (w : FreeGroup (Fin 2)) :
    ∀ (d : DihedralGroup 0) (t : ZMod 4), good (d, Multiplicative.ofAdd t) →
      ∃ d' t', limMark w * (d, Multiplicative.ofAdd t) = (d', Multiplicative.ofAdd t') ∧
        good (d', Multiplicative.ofAdd t') ∧
        fQ n (limMark w * (d, Multiplicative.ofAdd t)) = qM n w * fQ n (d, Multiplicative.ofAdd t) := by
  induction w using FreeGroup.induction_on with
  | C1 => intro d t h; exact ⟨d, t, by simp, h, by simp⟩
  | of x =>
    intro d t h
    try rw [pure_eq]
    fin_cases x
    · obtain ⟨h1, h2⟩ := stepQ n (r 1, 1) (a 1) (Or.inl ⟨rfl, rfl⟩) d t h
      refine ⟨((r 1, 1) * (d, Multiplicative.ofAdd t)).1,
        Multiplicative.toAdd ((r 1, 1) * (d, Multiplicative.ofAdd t)).2, rfl, h1, ?_⟩
      simpa [limMark, qM] using h2
    · obtain ⟨h1, h2⟩ := stepQ n (sr 0, Multiplicative.ofAdd 1) (xa 0)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) d t h
      refine ⟨((sr 0, Multiplicative.ofAdd 1) * (d, Multiplicative.ofAdd t)).1,
        Multiplicative.toAdd ((sr 0, Multiplicative.ofAdd 1) * (d, Multiplicative.ofAdd t)).2,
        rfl, h1, ?_⟩
      simpa [limMark, qM] using h2
  | inv_of x =>
    intro d t h
    try rw [pure_eq]
    fin_cases x
    · obtain ⟨h1, h2⟩ := stepQ n ((r 1, 1))⁻¹ (a 1)⁻¹ (Or.inr (Or.inl ⟨rfl, rfl⟩)) d t h
      refine ⟨(((r 1, 1))⁻¹ * (d, Multiplicative.ofAdd t)).1,
        Multiplicative.toAdd (((r 1, 1))⁻¹ * (d, Multiplicative.ofAdd t)).2, rfl, h1, ?_⟩
      simpa [limMark, qM] using h2
    · obtain ⟨h1, h2⟩ := stepQ n (sr 0, Multiplicative.ofAdd 1)⁻¹ (xa 0)⁻¹
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) d t h
      refine ⟨((sr 0, Multiplicative.ofAdd 1)⁻¹ * (d, Multiplicative.ofAdd t)).1,
        Multiplicative.toAdd ((sr 0, Multiplicative.ofAdd 1)⁻¹ * (d, Multiplicative.ofAdd t)).2,
        rfl, h1, ?_⟩
      simpa [limMark, qM] using h2
  | mul x y hx hy =>
    intro d t h
    obtain ⟨d1, t1, e1, g1, f1⟩ := hy d t h
    obtain ⟨d2, t2, e2, g2, f2⟩ := hx d1 t1 g1
    refine ⟨d2, t2, ?_, g2, ?_⟩
    · rw [map_mul, mul_assoc, e1, e2]
    · rw [map_mul, mul_assoc, e1, f2, ← e1, f1, map_mul, mul_assoc]

noncomputable def sM (N : ℕ) : FreeGroup (Fin 2) →* DihedralGroup N × Multiplicative (ZMod 4) :=
  FreeGroup.lift ![(r 1, 1), (sr 0, Multiplicative.ofAdd 1)]

lemma keyS (N : ℕ) (w : FreeGroup (Fin 2)) :
    ∀ p : L, gS N (limMark w * p) = sM N w * gS N p := by
  induction w using FreeGroup.induction_on with
  | C1 => intro p; simp
  | of x =>
    intro p
    try rw [pure_eq]
    fin_cases x
    · simpa [limMark, sM] using stepS N _ _ (Or.inl ⟨rfl, rfl⟩) p
    · simpa [limMark, sM] using stepS N _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) p
  | inv_of x =>
    intro p
    try rw [pure_eq]
    fin_cases x
    · simpa [limMark, sM] using stepS N _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) p
    · simpa [limMark, sM] using stepS N _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) p
  | mul x y hx hy =>
    intro p
    rw [map_mul, mul_assoc, hx, hy, map_mul, mul_assoc]


lemma qa_eq_one (n : ℕ) (i : ZMod (2 * n)) : (a i : QuaternionGroup n) = 1 ↔ i = 0 := by
  rw [QuaternionGroup.one_def]; exact QuaternionGroup.a.injEq _ _ ▸ Iff.rfl

lemma qxa_ne_one (n : ℕ) (i : ZMod (2 * n)) : (xa i : QuaternionGroup n) ≠ 1 := by
  rw [QuaternionGroup.one_def]; intro h; cases h

lemma dr_eq_one (N : ℕ) (i : ZMod N) : (r i : DihedralGroup N) = 1 ↔ i = 0 := by
  rw [DihedralGroup.one_def]; exact DihedralGroup.r.injEq _ _ ▸ Iff.rfl

lemma dsr_ne_one (N : ℕ) (i : ZMod N) : (sr i : DihedralGroup N) ≠ 1 := by
  rw [DihedralGroup.one_def]; intro h; cases h

lemma cz_eq_zero (N : ℕ) (m : ℤ) : cz N m = 0 ↔ (N : ℤ) ∣ m :=
  ZMod.intCast_zmod_eq_zero_iff_dvd m N

lemma cz_small (N : ℕ) (m : ℤ) (h : |m| < N) : cz N m = 0 ↔ m = 0 := by
  rw [cz_eq_zero]
  exact ⟨fun hd => Int.eq_zero_of_abs_lt_dvd hd h, fun hm => hm ▸ dvd_zero _⟩

lemma ev_lt (m : ℤ) : ∀ᶠ i in atTop, |m| < (2 : ℤ) ^ i := by
  filter_upwards [eventually_ge_atTop m.natAbs] with i hi
  have h := Nat.lt_two_pow_self (n := i)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast lt_of_le_of_lt hi h

lemma evQ (d : DihedralGroup 0) (t : ZMod 4) (h : good (d, Multiplicative.ofAdd t)) :
    ∀ᶠ i in atTop, (fQ (2 ^ i) (d, Multiplicative.ofAdd t) = 1 ↔ (d, Multiplicative.ofAdd t) = 1) := by
  rcases d with m | m <;> rcases z4cases t with rfl | rfl | rfl | rfl <;>
    simp [good, z11, z3p2, z3p3, z12, z13, zm1, zm12, zm13, z3p1, z2p1, z01, z02, z03, z10, z12n, z13n, z20, z21, z23, z30, z31, z32] at h
  all_goals
    change ℤ at m
    filter_upwards [ev_lt m] with i hi
    simp [z11, z3p2, z3p3, z12, z13, zm1, zm12, zm13, z3p1, z2p1, z01, z02, z03, z10, z12n, z13n, z20, z21, z23, z30, z31, z32, fQ, qa_eq_one, qxa_ne_one, dr_eq_one, dsr_ne_one, Prod.ext_iff]
  · exact (cz_small (2 * 2 ^ i) m (by push_cast; linarith [pow_pos (two_pos : (0 : ℤ) < 2) i])).trans
      (dr_eq_one 0 m).symm
  · intro h0
    have e : ((m + 2 ^ i : ℤ) : ZMod (2 * 2 ^ i)) = 0 := by push_cast; exact h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
    have := Int.eq_zero_of_abs_lt_dvd e (by push_cast; rw [abs_lt] at hi ⊢; constructor <;> linarith)
    have h2 : (0 : ℤ) < 2 ^ i := by positivity
    rw [abs_lt] at hi
    linarith

lemma evS (d : DihedralGroup 0) (t : ZMod 4) :
    ∀ᶠ i in atTop, (gS (2 ^ (i + 1)) (d, Multiplicative.ofAdd t) = 1 ↔ (d, Multiplicative.ofAdd t) = 1) := by
  rcases d with m | m
  all_goals
    change ℤ at m
    filter_upwards [ev_lt m] with i hi
    simp [z11, z3p2, z3p3, z12, z13, zm1, zm12, zm13, z3p1, z2p1, z01, z02, z03, z10, z12n, z13n, z20, z21, z23, z30, z31, z32, gS, dr_eq_one, dsr_ne_one, Prod.ext_iff]
  · intro _
    exact (cz_small (2 ^ (i + 1)) m (by push_cast; rw [pow_succ]; linarith [pow_pos (two_pos : (0 : ℤ) < 2) i])).trans
      (dr_eq_one 0 m).symm
  · exact fun h => absurd h (dsr_ne_one 0 m)

lemma gS_one (N : ℕ) : gS N 1 = 1 := by
  show gS N (r 0, 1) = 1
  simp [gS]

lemma fQ_one (n : ℕ) : fQ n ((r 0, Multiplicative.ofAdd 0) : L) = 1 := by
  simp [z11, z3p2, z3p3, z12, z13, zm1, zm12, zm13, z3p1, z2p1, z01, z02, z03, z10, z12n, z13n, z20, z21, z23, z30, z31, z32, fQ]

lemma one_L : ((r 0, Multiplicative.ofAdd 0) : L) = 1 := rfl

lemma part1 (w : FreeGroup (Fin 2)) :
    ∀ᶠ i in atTop, (semiMark i w = 1 ↔ limMark w = 1) := by
  have hs : ∀ i, semiMark i w = gS (2 ^ (i + 1)) (limMark w) := fun i => by
    have := keyS (2 ^ (i + 1)) w 1
    rw [mul_one, gS_one, mul_one] at this
    rw [this]
    rfl
  have h := evS (limMark w).1 (Multiplicative.toAdd (limMark w).2)
  simp only [ofAdd_toAdd, Prod.mk.eta] at h
  filter_upwards [h] with i hi
  rw [hs]
  exact hi

lemma part2 (w : FreeGroup (Fin 2)) :
    ∀ᶠ i in atTop, (quatMark i w = 1 ↔ limMark w = 1) := by
  obtain ⟨d', t', e, g, -⟩ := keyQ 1 w (r 0) 0 (by simp [good])
  rw [one_L, mul_one] at e
  filter_upwards [evQ d' t' g] with i hi
  obtain ⟨_, _, _, _, f⟩ := keyQ (2 ^ i) w (r 0) 0 (by simp [good])
  rw [fQ_one, one_L, mul_one, mul_one] at f
  rw [show quatMark i w = qM (2 ^ i) w from rfl, ← f, e]
  exact hi

lemma part3 (m : ℤ) (h : limMark (FreeGroup.of 0) ^ m = 1) : m = 0 := by
  have h1 := congrArg Prod.fst h
  rw [show (limMark (FreeGroup.of 0) ^ m).1 = (limMark (FreeGroup.of 0)).1 ^ m from rfl] at h1
  simp [limMark, r_one_zpow] at h1
  exact (dr_eq_one 0 _).1 h1

lemma part4 : orderOf (limMark (FreeGroup.of 1)) = 4 := by
  simp [limMark, Prod.orderOf, orderOf_sr, orderOf_ofAdd_eq_addOrderOf]
  decide

lemma part5 :
    limMark (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0) = 1 := by
  simp [limMark, Prod.inv_mk, sr_mul_r, sr_mul_sr, inv_sr]

end W236445

theorem OMA.solution : type_of% @OMA.S_mo_236445_c2.main :=
  ⟨W236445.part1, W236445.part2, W236445.part3, W236445.part4, W236445.part5⟩
