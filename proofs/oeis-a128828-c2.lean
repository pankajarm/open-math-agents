import OMAStatements.S_oeis_a128828_c2
import Mathlib

/-! Refutation of oeis-a128828-c2. Every counted hexagon is aligned with the original one (a side on
a drawn line forces its vertex vector to be a real multiple of a power of the rotation applied to
(1, 0)); with s the square root of 3, every drawn point has its three levels s x + y, 2 y and
-s x + y in s Z, so the side of the hexagon and its center levels are integers, and containment
bounds them. At n = 23 this puts the
hexagons inside the image of a finite set of 13824 integer triples, fewer than the formula asks. -/

namespace KD0Hex

open OMA.S_oeis_a128828_c2

lemma hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma spos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

lemma rot_add (p q : ℝ × ℝ) : rot (p + q) = rot p + rot q := by
  ext <;> simp [rot] <;> ring

lemma rot_smul (t : ℝ) (p : ℝ × ℝ) : rot (t • p) = t • rot p := by
  ext <;> simp [rot] <;> ring

lemma rot_neg (p : ℝ × ℝ) : rot (-p) = -rot p := by
  ext <;> simp [rot] <;> ring

lemma rot_sub (p q : ℝ × ℝ) : rot (p - q) = rot p - rot q := by
  ext <;> simp [rot] <;> ring

lemma iter_sub (k : ℕ) (p q : ℝ × ℝ) : rot^[k] (p - q) = rot^[k] p - rot^[k] q := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, rot_sub, ih]

lemma iter_smul (k : ℕ) (t : ℝ) (p : ℝ × ℝ) : rot^[k] (t • p) = t • rot^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, rot_smul, ih]

lemma rot2 (w : ℝ × ℝ) : rot^[2] w = rot w - w := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  ext <;> simp [rot] <;> ring_nf <;> rw [hs2] <;> ring

lemma rot3 (w : ℝ × ℝ) : rot^[3] w = -w := by
  rw [Function.iterate_succ_apply', rot2, rot_sub, show rot (rot w) = rot^[2] w from rfl, rot2]
  abel

lemma rot6 (w : ℝ × ℝ) : rot^[6] w = w := by
  rw [show 6 = 3 + 3 from rfl, Function.iterate_add_apply, rot3, rot3, neg_neg]

lemma t1 (r : ℝ) : rot^[1] (r, 0) = (r / 2, (Real.sqrt 3) * r / 2) := by
  ext <;> simp [rot] <;> ring

lemma t2 (r : ℝ) : rot^[2] (r, 0) = (-r / 2, (Real.sqrt 3) * r / 2) := by
  rw [rot2]; ext <;> simp [rot] <;> ring

lemma t3 (r : ℝ) : rot^[3] (r, 0) = (-r, 0) := by
  rw [rot3]; ext <;> simp

lemma t4 (r : ℝ) : rot^[4] (r, 0) = (-r / 2, -((Real.sqrt 3) * r / 2)) := by
  rw [Function.iterate_succ_apply', rot3]; ext <;> simp [rot] <;> ring

lemma t5 (r : ℝ) : rot^[5] (r, 0) = (r / 2, -((Real.sqrt 3) * r / 2)) := by
  rw [show 5 = 2 + 3 from rfl, Function.iterate_add_apply, rot3, rot2]
  ext <;> simp [rot] <;> ring

lemma t6 (r : ℝ) : rot^[6] (r, 0) = (r, 0) := rot6 _

/-- One rotation of the vertex vector does not change a cyclic condition on consecutive
vertices. -/
lemma cyc1 (R : ℝ × ℝ → ℝ × ℝ → Prop) (w : ℝ × ℝ)
    (H : ∀ k < 6, R (rot^[k] (rot w)) (rot^[k + 1] (rot w))) :
    ∀ k < 6, R (rot^[k] w) (rot^[k + 1] w) := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have := H 5 (by norm_num)
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, rot6,
      show Nat.succ 6 = 6 + 1 from rfl, Function.iterate_add_apply, rot6] at this
    simpa using this
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := H j (by omega)
    rwa [← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at this

lemma cyc (R : ℝ × ℝ → ℝ × ℝ → Prop) (e : ℕ) : ∀ (w : ℝ × ℝ),
    (∀ k < 6, R (rot^[k] (rot^[e] w)) (rot^[k + 1] (rot^[e] w))) →
    ∀ k < 6, R (rot^[k] w) (rot^[k + 1] w) := by
  induction e with
  | zero => intro w H; simpa using H
  | succ e ih =>
    intro w H
    rw [Function.iterate_succ_apply] at H
    exact cyc1 R w (ih (rot w) H)

lemma img1 (f : ℝ × ℝ → ℝ × ℝ) (w : ℝ × ℝ) :
    (Finset.range 6).image (fun k => f (rot^[k] (rot w))) =
      (Finset.range 6).image (fun k => f (rot^[k] w)) := by
  ext q
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h5 : k = 5
    · subst h5
      refine ⟨0, by norm_num, ?_⟩
      rw [← Function.iterate_succ_apply, rot6]; rfl
    · exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply]⟩
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · refine ⟨5, by norm_num, ?_⟩
      rw [← Function.iterate_succ_apply, rot6]; rfl
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact ⟨j, by omega, by rw [Function.iterate_succ_apply]⟩

lemma img (f : ℝ × ℝ → ℝ × ℝ) (e : ℕ) : ∀ (w : ℝ × ℝ),
    (Finset.range 6).image (fun k => f (rot^[k] (rot^[e] w))) =
      (Finset.range 6).image (fun k => f (rot^[k] w)) := by
  induction e with
  | zero => intro w; rfl
  | succ e ih =>
    intro w
    rw [show (fun k => f (rot^[k] (rot^[e + 1] w))) = (fun k => f (rot^[k] (rot^[e] (rot w))))
      from by funext k; rw [Function.iterate_succ_apply], ih (rot w), img1]

/-- The vertices of the original hexagon, explicitly. -/
lemma Wtab (n k : ℕ) (hk : k ≤ 6) : W n k = rot^[k] ((n : ℝ) + 1, 0) := rfl

/-- A linear level function. -/
def lev (α β : ℝ) (p : ℝ × ℝ) : ℝ := α * p.1 + β * p.2

lemma lev_add (α β : ℝ) (p q : ℝ × ℝ) : lev α β (p + q) = lev α β p + lev α β q := by
  simp [lev]; ring

lemma lev_line (α β : ℝ) (p d : ℝ × ℝ) (t : ℝ) :
    lev α β (p + t • d) = lev α β p + t * lev α β d := by
  simp [lev]; ring

lemma lev_W (n k : ℕ) (hk : k < 7) (α β : ℝ)
    (hαβ : (α = (Real.sqrt 3) ∧ β = 1) ∨ (α = 0 ∧ β = 2) ∨ (α = -(Real.sqrt 3) ∧ β = 1)) :
    ∃ z : ℤ, lev α β (W n k) = (Real.sqrt 3) * (z * ((n : ℝ) + 1)) := by
  rw [W]
  interval_cases k <;>
    simp only [Function.iterate_zero_apply, t1, t2, t3, t4, t5, t6] <;>
    rcases hαβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | (refine ⟨0, ?_⟩; simp only [lev]; push_cast; ring_nf; done)
    | (refine ⟨1, ?_⟩; simp only [lev]; push_cast; ring_nf; done)
    | (refine ⟨-1, ?_⟩; simp only [lev]; push_cast; ring_nf; done)

lemma lev_pt (n : ℕ) (α β : ℝ)
    (hαβ : (α = (Real.sqrt 3) ∧ β = 1) ∨ (α = 0 ∧ β = 2) ∨ (α = -(Real.sqrt 3) ∧ β = 1)) (p : ℝ × ℝ)
    (hp : (∃ k < 6, p = W n k) ∨ ∃ k < 6, ∃ i : ℕ, p = P n k i) :
    ∃ z : ℤ, lev α β p = (Real.sqrt 3) * z := by
  rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, i, rfl⟩
  · obtain ⟨z, hz⟩ := lev_W n k (by omega) α β hαβ
    exact ⟨z * ((n : ℤ) + 1), by rw [hz]; push_cast; ring⟩
  · obtain ⟨z, hz⟩ := lev_W n k (by omega) α β hαβ
    obtain ⟨z', hz'⟩ := lev_W n (k + 1) (by omega) α β hαβ
    refine ⟨z * ((n : ℤ) + 1) + i * (z' - z), ?_⟩
    have hm : ((n : ℝ) + 1) ≠ 0 := by positivity
    have : lev α β (P n k i) = lev α β (W n k) +
        ((i : ℝ) / ((n : ℝ) + 1)) * (lev α β (W n (k + 1)) - lev α β (W n k)) := by
      simp [P, lev]; ring
    rw [this, hz, hz']
    push_cast
    field_simp
    try ring

lemma drawn_form (n : ℕ) (l : Set (ℝ × ℝ)) (hl : l ∈ Drawn n) :
    ∃ p : ℝ × ℝ, ∃ j : ℕ, l = Line p (W n (j + 1) - W n j) ∧
      ((∃ k < 6, p = W n k) ∨ ∃ k < 6, ∃ i : ℕ, p = P n k i) := by
  rcases hl with ⟨k, hk, rfl⟩ | ⟨k, hk, i, -, -, j, -, rfl⟩
  · exact ⟨W n k, k, rfl, Or.inl ⟨k, hk, rfl⟩⟩
  · exact ⟨P n k i, j, rfl, Or.inr ⟨k, hk, i, rfl⟩⟩

/-- Two distinct points of a line with equal level have the level of the base point. -/
lemma onlevel (α β : ℝ) {p d q1 q2 : ℝ × ℝ} (h1 : q1 ∈ Line p d) (h2 : q2 ∈ Line p d)
    (hne : q1 ≠ q2) (heq : lev α β q1 = lev α β q2) : lev α β q1 = lev α β p := by
  obtain ⟨t1, rfl⟩ := h1
  obtain ⟨t2, rfl⟩ := h2
  rw [lev_line, lev_line] at heq
  rw [lev_line]
  have : (t1 - t2) * lev α β d = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by rw [show t1 = t2 by linarith]) hne
  · rw [h]; ring

lemma hull_le (n : ℕ) (α β b : ℝ) (hW : ∀ k < 6, lev α β (W n k) ≤ b) {q : ℝ × ℝ}
    (hq : q ∈ convexHull ℝ (W n '' Set.Iio 6)) : lev α β q ≤ b := by
  have hlin : IsLinearMap ℝ (lev α β) :=
    ⟨fun x y => by simp [lev]; ring, fun c x => by simp [lev]; ring⟩
  have hsub : W n '' Set.Iio 6 ⊆ {w | lev α β w ≤ b} := by
    rintro _ ⟨k, hk, rfl⟩; exact hW k hk
  exact convexHull_min hsub (convex_halfSpace_le hlin b) hq

lemma hullW (n : ℕ) (α β : ℝ)
    (hαβ : (α = (Real.sqrt 3) ∧ β = 1) ∨ (α = 0 ∧ β = 2) ∨ (α = -(Real.sqrt 3) ∧ β = 1) ∨
      (α = -(Real.sqrt 3) ∧ β = -1) ∨ (α = 0 ∧ β = -2) ∨ (α = (Real.sqrt 3) ∧ β = -1)) :
    ∀ k < 6, lev α β (W n k) ≤ (Real.sqrt 3) * ((n : ℝ) + 1) := by
  intro k hk
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsm := mul_pos spos hm
  rw [W]
  interval_cases k <;>
    simp only [Function.iterate_zero_apply, t1, t2, t3, t4, t5] <;>
    rcases hαβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [lev] <;> nlinarith [hs2, spos, hm, hsm]

/-- The canonical hexagon with apothem h and center levels x, y. -/
noncomputable def G (h x y : ℤ) : Finset (ℝ × ℝ) :=
  (Finset.range 6).image (fun k => ((((x : ℝ) - y) / 2, (Real.sqrt 3) * ((x : ℝ) + y) / 2) : ℝ × ℝ) +
    rot^[k] ((h : ℝ), 0))

lemma canon (n : ℕ) (V : Finset (ℝ × ℝ)) (hV : V ∈ Hexagons n) :
    ∃ h x y : ℤ, 1 ≤ h ∧ x + h ≤ n + 1 ∧ h - x ≤ n + 1 ∧ y + h ≤ n + 1 ∧ h - y ≤ n + 1 ∧
      x + y + h ≤ n + 1 ∧ h - x - y ≤ n + 1 ∧ V = G h x y := by
  obtain ⟨c, v, hv0, rfl, hside, hhull⟩ := hV
  -- Step A, the vertex vector is a real multiple of a rotated (1, 0).
  obtain ⟨l, hl, h1, h2⟩ := hside 0 (by norm_num)
  obtain ⟨p, j, rfl, -⟩ := drawn_form n l hl
  obtain ⟨u1, ht1⟩ := h1
  obtain ⟨u2, ht2⟩ := h2
  simp only [Function.iterate_zero_apply, zero_add, Function.iterate_one] at ht1 ht2
  have hd : W n (j + 1) - W n j = rot^[j + 2] ((n : ℝ) + 1, 0) := by
    rw [W, W, Function.iterate_succ_apply, ← iter_sub, ← rot2, ← Function.iterate_add_apply]
  have hrv : rot^[2] v = (u2 - u1) • rot^[j + 2] ((n : ℝ) + 1, 0) := by
    rw [rot2, ← hd]
    ext
    · have e1 := congrArg Prod.fst ht1; have e2 := congrArg Prod.fst ht2
      simp at e1 e2 ⊢; linarith
    · have e1 := congrArg Prod.snd ht1; have e2 := congrArg Prod.snd ht2
      simp at e1 e2 ⊢; linarith
  set lam : ℝ := (u2 - u1) * ((n : ℝ) + 1) with hlam
  have hv : v = rot^[j + 6] (lam, 0) := by
    have : v = rot^[4] (rot^[2] v) := by
      rw [← Function.iterate_add_apply]; exact (rot6 v).symm
    rw [this, hrv, ← iter_smul, ← Function.iterate_add_apply]
    rw [show 4 + (j + 2) = j + 6 by ring]
    congr 1; ext <;> simp [hlam]
  -- Reduce to the vertex vector (r, 0) with r > 0.
  obtain ⟨r, e, hr, hve⟩ : ∃ r : ℝ, ∃ e : ℕ, 0 < r ∧ v = rot^[e] (r, 0) := by
    rcases lt_trichotomy lam 0 with hneg | hzero | hpos
    · refine ⟨-lam, j + 6 + 3, by linarith, ?_⟩
      rw [hv, Function.iterate_add_apply rot (j + 6) 3, t3, neg_neg]
    · exfalso; apply hv0
      rw [hv, hzero, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ) • ((0 : ℝ), (0 : ℝ)) by simp, iter_smul,
        zero_smul]
    · exact ⟨lam, j + 6, hpos, hv⟩
  subst hve
  have hside' := cyc (fun a b => ∃ l ∈ Drawn n, c + a ∈ l ∧ c + b ∈ l) e (r, 0) hside
  have hhull' := cyc (fun a _ => c + a ∈ convexHull ℝ (W n '' Set.Iio 6)) e (r, 0) hhull
  rw [img (fun q => c + q) e (r, 0)]
  -- Step B, levels of the sides 0, 1, 2.
  have side_lev : ∀ k < 3, ∀ α β : ℝ,
      ((α = (Real.sqrt 3) ∧ β = 1) ∨ (α = 0 ∧ β = 2) ∨ (α = -(Real.sqrt 3) ∧ β = 1)) →
      c + rot^[k] (r, 0) ≠ c + rot^[k + 1] (r, 0) →
      lev α β (c + rot^[k] (r, 0)) = lev α β (c + rot^[k + 1] (r, 0)) →
      ∃ z : ℤ, lev α β (c + rot^[k] (r, 0)) = (Real.sqrt 3) * z := by
    intro k hk α β hαβ hne heq
    obtain ⟨l, hl, hq1, hq2⟩ := hside' k (by omega)
    obtain ⟨p, j, rfl, hp⟩ := drawn_form n l hl
    rw [onlevel α β hq1 hq2 hne heq]
    exact lev_pt n α β hαβ p hp
  have hsne : (Real.sqrt 3) ≠ 0 := spos.ne'
  have hrne : r ≠ 0 := hr.ne'
  obtain ⟨z0, hz0⟩ := side_lev 0 (by norm_num) (Real.sqrt 3) 1 (Or.inl ⟨rfl, rfl⟩)
    (by
      rw [Function.iterate_zero_apply, t1]; intro h; have := congrArg Prod.snd h
      simp only [Prod.snd_add] at this; nlinarith [mul_pos spos hr])
    (by rw [Function.iterate_zero_apply, t1]; simp [lev]; ring)
  obtain ⟨z1, hz1⟩ := side_lev 1 (by norm_num) 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (by
      rw [t1, t2]; intro h; have := congrArg Prod.fst h
      simp only [Prod.fst_add] at this; linarith)
    (by rw [t1, t2]; simp [lev])
  obtain ⟨z2, hz2⟩ := side_lev 2 (by norm_num) (-(Real.sqrt 3)) 1 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (by
      rw [t2, t3]; intro h; have := congrArg Prod.fst h
      simp only [Prod.fst_add] at this; linarith)
    (by rw [t2, t3]; simp [lev]; ring)
  rw [Function.iterate_zero_apply] at hz0
  rw [t1] at hz1
  rw [t2] at hz2
  simp only [lev, Prod.fst_add, Prod.snd_add] at hz0 hz1 hz2
  -- The apothem and the center levels are integers.
  set h : ℤ := z0 + z2 - z1 with hh
  have hrh : r = h := by
    have : (Real.sqrt 3) * r = (Real.sqrt 3) * (h : ℝ) := by rw [hh]; push_cast; nlinarith [hz0, hz1, hz2]
    exact mul_left_cancel₀ hsne this
  set x : ℤ := z0 - h with hx
  set y : ℤ := z2 - h with hy
  have hc1 : c.1 = ((x : ℝ) - y) / 2 := by
    have : (Real.sqrt 3) * c.1 = (Real.sqrt 3) * (((x : ℝ) - y) / 2) := by
      rw [hx, hy]; push_cast; rw [← hrh]; nlinarith [hz0, hz2]
    exact mul_left_cancel₀ hsne this
  have hc2 : c.2 = (Real.sqrt 3) * ((x : ℝ) + y) / 2 := by
    rw [hx, hy]; push_cast; rw [← hrh]; nlinarith [hz0, hz2]
  have hc : c = ((((x : ℝ) - y) / 2, (Real.sqrt 3) * ((x : ℝ) + y) / 2) : ℝ × ℝ) := Prod.ext hc1 hc2
  -- Containment bounds.
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have B : ∀ k < 6, ∀ α β : ℝ,
      ((α = (Real.sqrt 3) ∧ β = 1) ∨ (α = 0 ∧ β = 2) ∨ (α = -(Real.sqrt 3) ∧ β = 1) ∨
        (α = -(Real.sqrt 3) ∧ β = -1) ∨ (α = 0 ∧ β = -2) ∨ (α = (Real.sqrt 3) ∧ β = -1)) →
      lev α β (c + rot^[k] (r, 0)) ≤ (Real.sqrt 3) * ((n : ℝ) + 1) :=
    fun k hk α β hαβ => hull_le n α β _ (hullW n α β hαβ) (hhull' k hk)
  have b0 := B 0 (by norm_num) (Real.sqrt 3) 1 (Or.inl ⟨rfl, rfl⟩)
  have b3 := B 3 (by norm_num) (-(Real.sqrt 3)) (-1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have b2 := B 2 (by norm_num) (-(Real.sqrt 3)) 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have b0' := B 0 (by norm_num) (Real.sqrt 3) (-1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  have b1 := B 1 (by norm_num) 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have b4 := B 4 (by norm_num) 0 (-2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  rw [Function.iterate_zero_apply] at b0 b0'
  rw [t3] at b3; rw [t2] at b2; rw [t1] at b1; rw [t4] at b4
  rw [hc, hrh] at b0 b3 b2 b0' b1 b4
  simp only [lev, Prod.fst_add, Prod.snd_add] at b0 b3 b2 b0' b1 b4
  have r0 : (x : ℝ) + h ≤ (n : ℝ) + 1 := by nlinarith [hs2, spos]
  have r3 : (h : ℝ) - x ≤ (n : ℝ) + 1 := by nlinarith [hs2, spos]
  have r2 : (y : ℝ) + h ≤ (n : ℝ) + 1 := by nlinarith [hs2, spos]
  have r0' : (h : ℝ) - y ≤ (n : ℝ) + 1 := by nlinarith [hs2, spos]
  have r1 : (x : ℝ) + y + h ≤ (n : ℝ) + 1 := by nlinarith [hs2, spos]
  have r4 : (h : ℝ) - x - y ≤ (n : ℝ) + 1 := by nlinarith [hs2, spos]
  have hpos : (0 : ℝ) < h := hrh ▸ hr
  refine ⟨h, x, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hpos
  · exact_mod_cast r0
  · exact_mod_cast r3
  · exact_mod_cast r2
  · exact_mod_cast r0'
  · exact_mod_cast r1
  · exact_mod_cast r4
  · rw [G, hc, hrh]

/-- The finite set of triples, shifted to natural numbers. -/
def T : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range 25 ×ˢ Finset.range 49 ×ˢ Finset.range 49).filter
    (fun t : ℕ × ℕ × ℕ => 1 ≤ t.1 ∧ t.2.1 + t.1 ≤ 48 ∧ t.1 ≤ t.2.1 ∧ t.2.2 + t.1 ≤ 48 ∧
      t.1 ≤ t.2.2 ∧ t.2.1 + t.2.2 + t.1 ≤ 72 ∧ t.1 + 24 ≤ t.2.1 + t.2.2)

lemma T_card : T.card = 13824 := by decide +kernel

noncomputable def G' (t : ℕ × ℕ × ℕ) : Finset (ℝ × ℝ) :=
  G t.1 ((t.2.1 : ℤ) - 24) ((t.2.2 : ℤ) - 24)

set_option maxRecDepth 100000 in
lemma a23 : a 23 ≤ 13824 := by
  have hsub : Hexagons 23 ⊆ ((T.image G' : Finset (Finset (ℝ × ℝ))) : Set (Finset (ℝ × ℝ))) := by
    intro V hV
    obtain ⟨h, x, y, c1, c2, c3, c4, c5, c6, c7, hVe⟩ := canon 23 V hV
    rw [hVe]
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨(h.toNat, (x + 24).toNat, (y + 24).toNat), ?_, ?_⟩
    · rw [T, Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
        Finset.mem_range, Finset.mem_range]
      push_cast at c1 c2 c3 c4 c5 c6 c7
      dsimp only
      omega
    · simp only [G']
      congr 1 <;> omega
  calc a 23 = (Hexagons 23).ncard := rfl
    _ ≤ ((T.image G' : Finset (Finset (ℝ × ℝ))) : Set (Finset (ℝ × ℝ))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (T.image G').card := Set.ncard_coe_finset _
    _ ≤ T.card := Finset.card_image_le
    _ = 13824 := T_card

end KD0Hex

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a128828_c2.main) := by
  intro h
  have h23 := h 23 (by norm_num)
  have := KD0Hex.a23
  have : (OMA.S_oeis_a128828_c2.a 23 : ℤ) ≤ 13824 := by exact_mod_cast this
  norm_num at h23
  omega
