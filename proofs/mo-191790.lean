import OMAStatements.S_mo_191790
import Mathlib

namespace OMA.W3041d
open OMA.S_mo_191790

def Dset (s : Tile) : Finset (ℕ × ℕ) :=
  (Finset.range s.p ×ˢ Finset.range s.H) ∪ (Finset.Ico s.p s.U ×ˢ Finset.range s.d)

theorem mem_Dset (s : Tile) (e : ℕ × ℕ) : e ∈ Dset s ↔
    (e.1 < s.p ∧ e.2 < s.H) ∨ (s.p ≤ e.1 ∧ e.1 < s.U ∧ e.2 < s.d) := by
  simp only [Dset, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
  tauto

theorem card_Dset (s : Tile) : (Dset s).card = s.p * s.H + s.w * s.d := by
  rw [Dset, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_range, Nat.card_Ico, Tile.U]
    congr 2
    omega
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega

def Lat (a b c : ℕ) (s : Tile) : Prop :=
  ∀ m1 m2 : ℤ, (a : ℤ) ∣ b * m1 + c * m2 →
    ∃ i j : ℤ, m1 = i * (s.U : ℤ) - j * s.w ∧ m2 = j * (s.H : ℤ) - i * s.v

theorem sign_lemma (s : Tile) (x y x' y' : ℕ)
    (hD : (x < s.p ∧ y < s.H) ∨ (s.p ≤ x ∧ x < s.U ∧ y < s.d))
    (i j : ℤ) (h1 : (x' : ℤ) = x + (i * s.U - j * s.w)) (h2 : (y' : ℤ) = y + (j * s.H - i * s.v)) :
    0 ≤ i ∧ 0 ≤ j := by
  have hU : ((s.U : ℕ) : ℤ) = s.p + s.w := by simp [Tile.U]
  have hH : ((s.H : ℕ) : ℤ) = s.d + s.v := by simp [Tile.H]
  rw [hU] at h1
  rw [hH] at h2
  have hx' : (0:ℤ) ≤ x' := by positivity
  have hy' : (0:ℤ) ≤ y' := by positivity
  have hp : (0:ℤ) ≤ s.p := by positivity
  have hw : (0:ℤ) ≤ s.w := by positivity
  have hd : (0:ℤ) ≤ s.d := by positivity
  have hv : (0:ℤ) ≤ s.v := by positivity
  have hxU : (x : ℤ) < s.p + s.w := by
    rcases hD with h | h
    · have := h.1; omega
    · have := h.2.1; simp [Tile.U] at this; omega
  have hyH : (y : ℤ) < s.d + s.v := by
    rcases hD with h | h
    · have := h.2; simp [Tile.H] at this; omega
    · have := h.2.2; omega
  have hshape : (s.p : ℤ) ≤ x → (y : ℤ) < s.d := by
    intro hpx
    rcases hD with h | h
    · omega
    · have := h.2.2; omega
  by_contra hneg
  rcases not_and_or.mp hneg with hi | hj
  · push Not at hi
    rcases le_or_gt 0 j with hj | hj
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show i + 1 ≤ 0 by omega) (show (0:ℤ) ≤ s.p + s.w by omega),
        mul_nonneg hj hw]
    · rcases lt_trichotomy i j with h | h | h
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show i + 1 ≤ 0 by omega) hp,
          mul_nonpos_of_nonpos_of_nonneg (show i - j + 1 ≤ 0 by omega) hw]
      · subst h
        have e1 : (x' : ℤ) = x + i * s.p := by rw [h1]; ring
        have e2 : (y' : ℤ) = y + i * s.d := by rw [h2]; ring
        have h3 := mul_nonpos_of_nonpos_of_nonneg (show i + 1 ≤ 0 by omega) hp
        have h4 := mul_nonpos_of_nonpos_of_nonneg (show i + 1 ≤ 0 by omega) hd
        have : (s.p : ℤ) ≤ x := by nlinarith
        have := hshape this
        nlinarith
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show j + 1 ≤ 0 by omega) hd,
          mul_nonpos_of_nonpos_of_nonneg (show j - i + 1 ≤ 0 by omega) hv]
  · push Not at hj
    rcases le_or_gt 0 i with hi | hi
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show j + 1 ≤ 0 by omega) (show (0:ℤ) ≤ s.d + s.v by omega),
        mul_nonneg hi hv]
    · rcases lt_trichotomy i j with h | h | h
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show i + 1 ≤ 0 by omega) hp,
          mul_nonpos_of_nonpos_of_nonneg (show i - j + 1 ≤ 0 by omega) hw]
      · subst h
        have e1 : (x' : ℤ) = x + i * s.p := by rw [h1]; ring
        have e2 : (y' : ℤ) = y + i * s.d := by rw [h2]; ring
        have h3 := mul_nonpos_of_nonpos_of_nonneg (show i + 1 ≤ 0 by omega) hp
        have h4 := mul_nonpos_of_nonpos_of_nonneg (show i + 1 ≤ 0 by omega) hd
        have : (s.p : ℤ) ≤ x := by nlinarith
        have := hshape this
        nlinarith
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show j + 1 ≤ 0 by omega) hd,
          mul_nonpos_of_nonpos_of_nonneg (show j - i + 1 ≤ 0 by omega) hv]

theorem cong_dvd (a b c x y x' y' : ℕ) (h : (b * x' + c * y') % a = (b * x + c * y) % a) :
    (a : ℤ) ∣ b * ((x' : ℤ) - x) + c * ((y' : ℤ) - y) := by
  have h2 : (b * x + c * y) ≡ (b * x' + c * y') [MOD a] := h.symm
  have h3 := h2.dvd
  push_cast at h3
  have e : (b : ℤ) * x' + c * y' - (b * x + c * y) = b * ((x' : ℤ) - x) + c * ((y' : ℤ) - y) := by ring
  rw [e] at h3
  exact h3

theorem opt (a b c q r : ℕ) (s : Tile) (hL : Lat a b c s) (hα : r * s.v ≤ q * s.U)
    (hβ : q * s.w ≤ r * s.H) (e : ℕ × ℕ) (he : e ∈ Dset s) (x y : ℕ)
    (hcong : (b * x + c * y) % a = (b * e.1 + c * e.2) % a) :
    q * e.1 + r * e.2 ≤ q * x + r * y := by
  obtain ⟨i, j, h1, h2⟩ := hL _ _ (cong_dvd a b c e.1 e.2 x y hcong)
  have hs := sign_lemma s e.1 e.2 x y ((mem_Dset s e).mp he) i j (by rw [← h1]; ring) (by rw [← h2]; ring)
  have hα' : (r : ℤ) * s.v ≤ q * s.U := by exact_mod_cast hα
  have hβ' : (q : ℤ) * s.w ≤ r * s.H := by exact_mod_cast hβ
  have key : ((q * x + r * y : ℕ) : ℤ) - ((q * e.1 + r * e.2 : ℕ) : ℤ) =
      i * ((q : ℤ) * s.U - r * s.v) + j * ((r : ℤ) * s.H - q * s.w) := by
    push_cast
    have e1 : (x : ℤ) = e.1 + (i * s.U - j * s.w) := by rw [← h1]; ring
    have e2 : (y : ℤ) = e.2 + (j * s.H - i * s.v) := by rw [← h2]; ring
    rw [e1, e2]; ring
  have : (0 : ℤ) ≤ ((q * x + r * y : ℕ) : ℤ) - ((q * e.1 + r * e.2 : ℕ) : ℤ) := by
    rw [key]
    exact add_nonneg (mul_nonneg hs.1 (by linarith)) (mul_nonneg hs.2 (by linarith))
  omega

theorem inj (a b c : ℕ) (s : Tile) (hL : Lat a b c s) (e e' : ℕ × ℕ) (he : e ∈ Dset s)
    (he' : e' ∈ Dset s) (hcong : (b * e'.1 + c * e'.2) % a = (b * e.1 + c * e.2) % a) : e' = e := by
  obtain ⟨i, j, h1, h2⟩ := hL _ _ (cong_dvd a b c e.1 e.2 e'.1 e'.2 hcong)
  have hs := sign_lemma s e.1 e.2 e'.1 e'.2 ((mem_Dset s e).mp he) i j (by rw [← h1]; ring)
    (by rw [← h2]; ring)
  have hs' := sign_lemma s e'.1 e'.2 e.1 e.2 ((mem_Dset s e').mp he') (-i) (-j)
    (by linear_combination (-1 : ℤ) * h1) (by linear_combination (-1 : ℤ) * h2)
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst hi hj
  simp at h1 h2
  ext <;> omega

theorem complete (a b c : ℕ) (s : Tile) (hL : Lat a b c s) (hsize : s.p * s.H + s.w * s.d = a)
    (ρ : ℕ) (hρ : ρ < a) : ∃ e ∈ Dset s, (b * e.1 + c * e.2) % a = ρ := by
  have ha : 0 < a := by omega
  set f : ℕ × ℕ → ℕ := fun e => (b * e.1 + c * e.2) % a with hf
  have hsub : (Dset s).image f ⊆ Finset.range a := by
    intro z hz
    simp only [Finset.mem_image] at hz
    obtain ⟨e, _, rfl⟩ := hz
    exact Finset.mem_range.mpr (Nat.mod_lt _ ha)
  have hcard : (Dset s).image f = Finset.range a := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, Finset.card_image_of_injOn, card_Dset, hsize]
    intro e he e' he' hee
    exact (inj a b c s hL e e' he he' hee.symm).symm
  have : ρ ∈ (Dset s).image f := by rw [hcard]; exact Finset.mem_range.mpr hρ
  simp only [Finset.mem_image] at this
  obtain ⟨e, he, hfe⟩ := this
  exact ⟨e, he, hfe⟩

end OMA.W3041d

namespace OMA.W3041d
open OMA.S_mo_191790

def Inv (a b c : ℕ) (s : Tile) : Prop :=
  1 ≤ s.p ∧ 1 ≤ s.d ∧ s.p * s.H + s.w * s.d = a ∧ Lat a b c s

theorem pivot_lemma (a b c q r : ℕ) (s : Tile) (hq : 1 ≤ q) (hinv : Inv a b c s)
    (hns : ¬ q * s.w ≤ r * s.H) :
    Inv a b c (pivot q r s) ∧ r * (pivot q r s).v ≤ q * (pivot q r s).U ∧
      (pivot q r s).w + 1 ≤ s.w ∧
      (q * (pivot q r s).w ≤ r * (pivot q r s).H ∨ 2 * (pivot q r s).w + 1 ≤ s.w) := by
  obtain ⟨hp, hd, hsize, hL⟩ := hinv
  obtain ⟨p, d, w, v⟩ := s
  simp only [Tile.H, Tile.U] at hp hd hsize hns
  set k := (p - 1) / w with hk
  set u := p - k * w with hu
  set t := d + k * (d + v) with ht
  set D := q * w - r * (d + v) with hD
  set M := q * u + r * t with hM
  set jt := (D - 1) / M + 1 with hjt
  set jf := w / u with hjf
  set j := min jf jt with hj
  have hpiv : pivot q r ⟨p, d, w, v⟩ = ⟨u, t, w - j * u, (d + v) + (j - 1) * t⟩ := rfl
  rw [hpiv]
  simp only [Tile.H, Tile.U]
  have hw1 : 1 ≤ w := by
    by_contra h0
    have : w = 0 := by omega
    rw [this, mul_zero] at hns
    exact hns (Nat.zero_le _)
  have hkw : k * w ≤ p - 1 := Nat.div_mul_le_self (p - 1) w
  have hkw2 : p - 1 < k * w + w := Nat.lt_div_mul_add hw1
  have hu1 : 1 ≤ u := by omega
  have hu2 : u ≤ w := by omega
  have hjf1 : 1 ≤ jf := Nat.div_pos hu2 (by omega)
  have hjfu : jf * u ≤ w := Nat.div_mul_le_self w u
  have hjt1 : 1 ≤ jt := by rw [hjt]; exact Nat.le_add_left 1 _
  have hj1 : 1 ≤ j := le_min hjf1 hjt1
  have hjle : j ≤ jf := min_le_left _ _
  have hjlt : j ≤ jt := min_le_right _ _
  have hju : j * u ≤ w := le_trans (Nat.mul_le_mul_right u hjle) hjfu
  have hDpos : r * (d + v) < q * w := by omega
  have hM1 : 1 ≤ M := by
    have : 1 ≤ q * u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hjtM : D ≤ jt * M := by
    have := Nat.lt_div_mul_add (a := D - 1) hM1
    have e : jt * M = (D - 1) / M * M + M := by rw [hjt, add_mul, one_mul]
    omega
  have hjtM2 : (jt - 1) * M ≤ D - 1 := by
    have e : jt - 1 = (D - 1) / M := by omega
    rw [e]; exact Nat.div_mul_le_self _ _
  have hjM : (j - 1) * M ≤ D - 1 := le_trans (Nat.mul_le_mul_right M (by omega)) hjtM2
  have hju1 : 1 ≤ j * u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have ht1 : 1 ≤ t := by rw [ht]; omega
  have hkw' : k * w ≤ p := by omega
  have hu' : (u : ℤ) = p - k * w := by rw [hu]; push_cast [hkw']; ring
  have ht' : (t : ℤ) = d + k * (d + v) := by rw [ht]; push_cast; ring
  refine ⟨⟨hu1, ht1, ?_, ?_⟩, ?_, by omega, ?_⟩
  · -- size
    have hsz : ((p * (d + v) + w * d : ℕ) : ℤ) = a := by rw [hsize]
    have goalZ : ((u * (t + (d + v + (j - 1) * t)) + (w - j * u) * t : ℕ) : ℤ) = a := by
      push_cast [hju, hj1]
      rw [hu', ht']
      push_cast at hsz
      linear_combination hsz
    exact_mod_cast goalZ
  · -- lattice
    intro m1 m2 hdvd
    obtain ⟨i, j0, h1, h2⟩ := hL m1 m2 hdvd
    simp only [Tile.H, Tile.U] at h1 h2 ⊢
    refine ⟨i * (1 + (k + 1) * j) - j0 * j, i * (1 - (k + 1) * (1 - j)) + j0 * (1 - j), ?_, ?_⟩
    · push_cast [hju, hj1] at h1 ⊢
      rw [hu']
      linear_combination h1
    · push_cast [hju, hj1] at h2 ⊢
      rw [ht']
      linear_combination h2
  · -- alpha condition
    have h3 : ((j - 1 : ℕ) : ℤ) * (q * u + r * t) + 1 + r * (d + v) ≤ q * w := by
      have : (j - 1) * M + 1 + r * (d + v) ≤ q * w := by omega
      exact_mod_cast this
    push_cast [hj1] at h3
    have goalZ : (r : ℤ) * ((d : ℤ) + v + ((j : ℤ) - 1) * t) ≤ q * ((u : ℤ) + ((w : ℤ) - j * u)) := by
      linarith
    have e1 : ((r * (d + v + (j - 1) * t) : ℕ) : ℤ) = (r : ℤ) * ((d : ℤ) + v + ((j : ℤ) - 1) * t) := by
      push_cast [hj1]; ring
    have e2 : ((q * (u + (w - j * u)) : ℕ) : ℤ) = q * ((u : ℤ) + ((w : ℤ) - j * u)) := by
      push_cast [hju]; ring
    have : ((r * (d + v + (j - 1) * t) : ℕ) : ℤ) ≤ ((q * (u + (w - j * u)) : ℕ) : ℤ) := by
      rw [e1, e2]; exact goalZ
    exact_mod_cast this
  · rcases le_total jf jt with h | h
    · right
      have hjeq : j = jf := min_eq_left h
      have hm := Nat.mod_add_div w u
      have hml := Nat.mod_lt w (show 0 < u by omega)
      have e : w - j * u = w % u := by
        rw [hjeq]
        have : u * (w / u) = jf * u := by rw [hjf, mul_comm]
        omega
      rw [e]
      have : u ≤ u * (w / u) := Nat.le_mul_of_pos_right u (by omega)
      omega
    · left
      have hjeq : j = jt := min_eq_right h
      rw [hjeq] at hju ⊢
      have hjt' : (D : ℤ) ≤ jt * (q * u + r * t) := by exact_mod_cast hjtM
      have hD' : (D : ℤ) = q * w - r * (d + v) := by
        rw [hD]; push_cast [hDpos.le]; ring
      zify [hju, hjt1]
      nlinarith [hjt', hD']

theorem stop_sweep (q r fuel : ℕ) (s : Tile) (h : q * s.w ≤ r * s.H) : sweep q r fuel s = (0, s) := by
  cases fuel with
  | zero => rfl
  | succ f => simp [sweep, h]

theorem sweep_lemma (a b c q r : ℕ) (hq : 1 ≤ q) (fuel : ℕ) : ∀ s : Tile, Inv a b c s →
    r * s.v ≤ q * s.U →
    Inv a b c (sweep q r fuel s).2 ∧ r * (sweep q r fuel s).2.v ≤ q * (sweep q r fuel s).2.U ∧
    (sweep q r fuel s).2.w ≤ s.w ∧
    (q * (sweep q r fuel s).2.w ≤ r * (sweep q r fuel s).2.H ∨
      2 ^ fuel * ((sweep q r fuel s).2.w + 1) ≤ s.w + 1) ∧
    ((sweep q r fuel s).1 = 0 → (sweep q r fuel s).2 = s) ∧
    (1 ≤ (sweep q r fuel s).1 → 2 ^ ((sweep q r fuel s).1 - 1) * ((sweep q r fuel s).2.w + 1) ≤ s.w) ∧
    (sweep q r fuel s).1 ≤ fuel := by
  induction fuel with
  | zero =>
    intro s hinv hα
    have e : sweep q r 0 s = (0, s) := rfl
    rw [e]
    simp only [pow_zero, one_mul, le_refl, or_true, true_and, and_true, imp_self]
    exact ⟨hinv, hα, by omega⟩
  | succ fuel ih =>
    intro s hinv hα
    by_cases hst : q * s.w ≤ r * s.H
    · rw [stop_sweep q r (fuel + 1) s hst]
      refine ⟨hinv, hα, le_refl _, Or.inl hst, fun _ => rfl, fun h => absurd h (by omega), by omega⟩
    · have hs : sweep q r (fuel + 1) s =
          ((sweep q r fuel (pivot q r s)).1 + 1, (sweep q r fuel (pivot q r s)).2) := by
        simp [sweep, hst]
      rw [hs]
      obtain ⟨P1, P2, P3, P4⟩ := pivot_lemma a b c q r s hq hinv hst
      obtain ⟨I1, I2, I3, I4, I5, I6, I7⟩ := ih (pivot q r s) P1 P2
      set z := sweep q r fuel (pivot q r s) with hz
      refine ⟨I1, I2, le_trans I3 (Nat.le_of_succ_le P3), ?_, fun h => absurd h (by omega), ?_, by omega⟩
      · rcases I4 with h | h
        · exact Or.inl h
        · rcases P4 with h' | h'
          · left
            have : z = (0, pivot q r s) := by rw [hz]; exact stop_sweep q r fuel _ h'
            rw [this]; exact h'
          · right
            rw [pow_succ]
            nlinarith
      · intro _
        rcases Nat.eq_zero_or_pos z.1 with h0 | h0
        · rw [I5 h0]
          have e0 : z.1 + 1 - 1 = 0 := by omega
          rw [e0, pow_zero, one_mul]
          exact P3
        · have hns : ¬ q * (pivot q r s).w ≤ r * (pivot q r s).H := by
            intro h'
            have : z = (0, pivot q r s) := by rw [hz]; exact stop_sweep q r fuel _ h'
            rw [this] at h0
            exact absurd h0 (lt_irrefl 0)
          have hP4 : 2 * (pivot q r s).w + 1 ≤ s.w := P4.resolve_left hns
          have h6 := I6 h0
          have e : z.1 + 1 - 1 = (z.1 - 1) + 1 := by omega
          rw [e, pow_succ]
          nlinarith

end OMA.W3041d

namespace OMA.W3041d
open OMA.S_mo_191790

theorem start_inv (a b c : ℕ) (ha : 0 < a) (hg : Nat.gcd (Nat.gcd b a) c = 1) :
    Inv a b c (start a b c) ∧ (start a b c).w < a ∧ (start a b c).v = 0 := by
  set d := Nat.gcd b a with hd
  set u := a / d with hu
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right b ha
  have hdu : u * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_right b a)
  have hupos : 0 < u := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_right b a)) hdpos
  set A := Nat.gcdA b a with hA
  set B := Nat.gcdB b a with hB
  set x : ℤ := (c : ℤ) * A % (u : ℤ) with hx
  have hx0 : 0 ≤ x := Int.emod_nonneg _ (by exact_mod_cast hupos.ne')
  have hxu : x < u := Int.emod_lt_of_pos _ (by exact_mod_cast hupos)
  set w := x.toNat with hw
  have hwx : (w : ℤ) = x := Int.toNat_of_nonneg hx0
  have hwu : w < u := by omega
  have hst : start a b c = ⟨u - w, d, w, 0⟩ := rfl
  rw [hst]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, rfl⟩
  · show 1 ≤ u - w
    omega
  · exact hdpos
  · show (u - w) * (d + 0) + w * d = a
    rw [add_zero, ← add_mul, Nat.sub_add_cancel hwu.le, hdu]
  rotate_left
  · show w < a
    have : u ≤ a := by rw [← hdu]; exact Nat.le_mul_of_pos_right u hdpos
    omega
  · intro m1 m2 hdvd
    simp only [Tile.H, Tile.U]
    set b' := b / d with hb'
    have hbd : b' * d = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b a)
    have hbZ : (b : ℤ) = b' * d := by exact_mod_cast hbd.symm
    have haZ : (a : ℤ) = u * d := by exact_mod_cast hdu.symm
    have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
    -- Bezout
    have hbez : (d : ℤ) = b * A + a * B := Nat.gcd_eq_gcd_ab b a
    have hbez' : (b' : ℤ) * A + u * B = 1 := by
      rw [hbZ, haZ] at hbez
      have : (d : ℤ) * ((b' : ℤ) * A + u * B - 1) = 0 := by linear_combination -hbez
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hdZ
      · linarith
    -- d divides m2
    have hcop : IsCoprime (d : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.mpr hg
    have hdm2 : (d : ℤ) ∣ m2 * c := by
      have h1 : (d : ℤ) ∣ (a : ℤ) := ⟨u, by rw [haZ]; ring⟩
      have h2 : (d : ℤ) ∣ b * m1 + c * m2 := h1.trans hdvd
      have h3 : (d : ℤ) ∣ b * m1 := ⟨b' * m1, by rw [hbZ]; ring⟩
      have : (d : ℤ) ∣ c * m2 := (Int.dvd_add_right h3).mp h2
      rw [mul_comm]; exact this
    obtain ⟨J, hJ⟩ := hcop.dvd_of_dvd_mul_right hdm2
    -- u divides b' m1 + c J
    have hu1 : (u : ℤ) ∣ b' * m1 + c * J := by
      have : (u : ℤ) * d ∣ (b' * m1 + c * J) * d := by
        rw [← haZ]
        have e : ((b' : ℤ) * m1 + c * J) * d = b * m1 + c * m2 := by rw [hbZ, hJ]; ring
        rw [e]; exact hdvd
      exact (mul_dvd_mul_iff_right hdZ).mp this
    have hu2 : (u : ℤ) ∣ c * A - w := by
      rw [hwx, hx]
      exact ⟨(c : ℤ) * A / u, by rw [Int.emod_def]; ring⟩
    have hkey : (b' : ℤ) * (m1 + J * w) = (b' * m1 + c * J) - J * b' * (c * A - w) - J * c * u * B := by
      linear_combination (c * J) * hbez'
    have hu3 : (u : ℤ) ∣ (b' : ℤ) * (m1 + J * w) := by
      rw [hkey]
      refine Dvd.dvd.sub (Dvd.dvd.sub hu1 (Dvd.dvd.mul_left hu2 _)) ⟨J * c * B, by ring⟩
    have hcop2 : IsCoprime (u : ℤ) (b' : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hdpos).symm
    obtain ⟨I, hI⟩ := hcop2.dvd_of_dvd_mul_left hu3
    refine ⟨I, J, ?_, ?_⟩
    · push_cast [hwu.le]
      linear_combination hI
    · rw [hJ]; push_cast; ring

end OMA.W3041d

namespace OMA.W3041d
open OMA.S_mo_191790

theorem block_eq (q r off W Hh : ℕ) :
    block q r off W Hh = 2 * ∑ x ∈ Finset.range W, ∑ y ∈ Finset.range Hh, (q * (off + x) + r * y) := by
  have hy := Finset.sum_range_id_mul_two Hh
  have hx := Finset.sum_range_id_mul_two W
  have inner : ∀ x : ℕ, ∑ y ∈ Finset.range Hh, (q * (off + x) + r * y) =
      Hh * (q * (off + x)) + r * ∑ y ∈ Finset.range Hh, y := by
    intro x
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.mul_sum]
  simp_rw [inner]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
  have hq : ∑ i ∈ Finset.range W, q * (off + i) = q * (W * off + ∑ i ∈ Finset.range W, i) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hq]
  unfold block
  set SW := ∑ x ∈ Finset.range W, x
  set SH := ∑ y ∈ Finset.range Hh, y
  set W1 := W - 1
  set H1 := Hh - 1
  zify at hx hy ⊢
  linear_combination (-((Hh : ℤ) * q)) * hx + (-((W : ℤ) * r)) * hy

theorem moment_eq (q r : ℕ) (s : Tile) :
    moment q r s = 2 * ∑ e ∈ Dset s, (q * e.1 + r * e.2) := by
  unfold moment
  rw [block_eq, block_eq, Dset, Finset.sum_union, Finset.sum_product, Finset.sum_product,
    Finset.sum_Ico_eq_sum_range]
  · simp only [zero_add, Tile.U, Nat.add_sub_cancel_left]
    ring
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega

end OMA.W3041d

namespace OMA.W3041d
open OMA.S_mo_191790

def psiF (b c : ℕ) (e : ℕ × ℕ) : ℕ := b * e.1 + c * e.2

def phiF (a b c : ℕ) (e : ℕ × ℕ) : ℕ := (b - a) * e.1 + (c - a) * e.2

theorem psi_phi (a b c : ℕ) (hab : a ≤ b) (hac : a ≤ c) (e : ℕ × ℕ) :
    psiF b c e = phiF a b c e + a * (e.1 + e.2) := by
  unfold psiF phiF
  zify [hab, hac]
  ring

theorem cell_bound (a b c : ℕ) (s : Tile) (hI : Inv a b c s) (e : ℕ × ℕ) (he : e ∈ Dset s) :
    e.1 + e.2 + 1 ≤ a := by
  obtain ⟨hp, hd, hsize, _⟩ := hI
  have hm := (mem_Dset s e).mp he
  simp only [Tile.U, Tile.H] at hm hsize
  have h1 : e.1 + 1 ≤ s.p + s.w := by omega
  have h2 : e.2 + 1 ≤ s.d + s.v := by omega
  nlinarith [Nat.mul_le_mul (show 1 ≤ s.p from hp) (show 1 ≤ s.d + s.v by omega),
    Nat.mul_le_mul (le_refl s.w) (show 1 ≤ s.d from hd),
    Nat.mul_le_mul (show 1 ≤ s.p from hp) (show 1 ≤ s.d from hd)]

theorem hilbert_formula (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c) (sφ sψ : Tile)
    (hIφ : Inv a b c sφ) (hIψ : Inv a b c sψ)
    (hφα : (c - a) * sφ.v ≤ (b - a) * sφ.U) (hφβ : (b - a) * sφ.w ≤ (c - a) * sφ.H)
    (hψα : c * sψ.v ≤ b * sψ.U) (hψβ : b * sψ.w ≤ c * sψ.H) (n : ℕ) (hn : a ≤ n + 2) :
    hilbert a b c n + (moment b c sψ - moment (b - a) (c - a) sφ) / (2 * a) = a * (n + 1) := by
  have hac : a ≤ c := by omega
  have hpp := psi_phi a b c hab.le hac
  -- choice of representatives
  have hGex : ∀ ρ : ℕ, ∃ g : ℕ × ℕ, ρ < a → g ∈ Dset sψ ∧ psiF b c g % a = ρ := by
    intro ρ
    by_cases h : ρ < a
    · obtain ⟨g, hg1, hg2⟩ := complete a b c sψ hIψ.2.2.2 hIψ.2.2.1 ρ h
      exact ⟨g, fun _ => ⟨hg1, hg2⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  have hFex : ∀ ρ : ℕ, ∃ f : ℕ × ℕ, ρ < a → f ∈ Dset sφ ∧ psiF b c f % a = ρ := by
    intro ρ
    by_cases h : ρ < a
    · obtain ⟨f, hf1, hf2⟩ := complete a b c sφ hIφ.2.2.2 hIφ.2.2.1 ρ h
      exact ⟨f, fun _ => ⟨hf1, hf2⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose G hG using hGex
  choose F hF using hFex
  -- optimality
  have optψ : ∀ g ∈ Dset sψ, ∀ x y : ℕ, (b * x + c * y) % a = psiF b c g % a →
      psiF b c g ≤ b * x + c * y :=
    fun g hg x y h => opt a b c b c sψ hIψ.2.2.2 hψα hψβ g hg x y h
  have optφ : ∀ f ∈ Dset sφ, ∀ x y : ℕ, (b * x + c * y) % a = psiF b c f % a →
      phiF a b c f ≤ (b - a) * x + (c - a) * y :=
    fun f hf x y h => opt a b c (b - a) (c - a) sφ hIφ.2.2.2 hφα hφβ f hf x y h
  -- the constants K
  set K : ℕ → ℕ := fun ρ => (psiF b c (G ρ) - phiF a b c (F ρ)) / a with hKdef
  have hK : ∀ ρ < a, psiF b c (G ρ) = phiF a b c (F ρ) + a * K ρ ∧
      K ρ + 1 ≤ a := by
    intro ρ hρ
    obtain ⟨hg1, hg2⟩ := hG ρ hρ
    obtain ⟨hf1, hf2⟩ := hF ρ hρ
    have h1 : phiF a b c (F ρ) ≤ psiF b c (G ρ) := by
      have := optφ (F ρ) hf1 (G ρ).1 (G ρ).2 (by unfold psiF at hg2 hf2 ⊢; rw [hg2, hf2])
      have e := hpp (G ρ)
      unfold phiF at this e ⊢
      omega
    have h2 : psiF b c (G ρ) ≤ psiF b c (F ρ) :=
      optψ (G ρ) hg1 (F ρ).1 (F ρ).2 (by unfold psiF at hg2 hf2 ⊢; rw [hg2, hf2])
    have hmod : psiF b c (G ρ) % a = phiF a b c (F ρ) % a := by
      have : psiF b c (F ρ) % a = phiF a b c (F ρ) % a := by
        rw [hpp (F ρ), Nat.add_mul_mod_self_left]
      rw [hg2, ← this, hf2]
    have hdvd : a ∣ psiF b c (G ρ) - phiF a b c (F ρ) :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    have e1 : psiF b c (G ρ) = phiF a b c (F ρ) + a * K ρ := by
      simp only [hKdef]
      rw [Nat.mul_div_cancel' hdvd]
      omega
    refine ⟨e1, ?_⟩
    have hcb := cell_bound a b c sφ hIφ (F ρ) hf1
    have e2 := hpp (F ρ)
    have : a * K ρ ≤ a * ((F ρ).1 + (F ρ).2) := by omega
    have := Nat.le_of_mul_le_mul_left this ha
    omega
  -- characterisation of the counted set
  have hT : exponents a b c 0 \ exponents a b c (n + 1) =
      ((Finset.range a).sigma (fun ρ => Finset.range (n + 1 - K ρ))).image
        (fun z : (_ : ℕ) × ℕ => psiF b c (G z.1) + a * z.2) := by
    ext z
    simp only [Set.mem_sdiff, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨i, x, y, -, hz⟩, hz2⟩
      set ρ := z % a with hρ
      have hρa : ρ < a := Nat.mod_lt _ ha
      obtain ⟨hg1, hg2⟩ := hG ρ hρa
      obtain ⟨hf1, hf2⟩ := hF ρ hρa
      have hcls : (b * x + c * y) % a = ρ := by
        rw [hρ, hz, add_assoc, Nat.mul_add_mod]
      have hle : psiF b c (G ρ) ≤ z := by
        have := optψ (G ρ) hg1 x y (by rw [hcls, hg2])
        omega
      have hzmod : z % a = psiF b c (G ρ) % a := by rw [hg2]
      obtain ⟨t, ht⟩ : a ∣ z - psiF b c (G ρ) :=
        Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hzmod)
      have hzt : z = psiF b c (G ρ) + a * t := by omega
      refine ⟨⟨ρ, t⟩, ⟨hρa, ?_⟩, hzt.symm⟩
      show t < n + 1 - K ρ
      by_contra hcon
      apply hz2
      obtain ⟨e1, _⟩ := hK ρ hρa
      have hcb := cell_bound a b c sφ hIφ (F ρ) hf1
      have e2 := hpp (F ρ)
      refine ⟨K ρ + t - ((F ρ).1 + (F ρ).2), (F ρ).1, (F ρ).2, by omega, ?_⟩
      unfold psiF at e2 e1 hzt
      unfold phiF at e2 e1
      have : (F ρ).1 + (F ρ).2 ≤ K ρ + t := by omega
      zify [this, hab.le, hac] at e1 e2 hzt ⊢
      linear_combination hzt + e1 - e2
    · rintro ⟨⟨ρ, t⟩, ⟨hρa, ht⟩, hz⟩
      simp only at hz ht
      obtain ⟨hg1, hg2⟩ := hG ρ hρa
      obtain ⟨hf1, hf2⟩ := hF ρ hρa
      obtain ⟨e1, hKa⟩ := hK ρ hρa
      constructor
      · refine ⟨t, (G ρ).1, (G ρ).2, Nat.zero_le _, ?_⟩
        rw [← hz]; unfold psiF; ring
      · rintro ⟨i, x, y, hlen, hz'⟩
        have hcls : (b * x + c * y) % a = psiF b c (F ρ) % a := by
          rw [hf2, ← hg2]
          have : (psiF b c (G ρ) + a * t) % a = psiF b c (G ρ) % a := Nat.add_mul_mod_self_left _ _ _
          rw [← this, hz, hz', add_assoc, Nat.mul_add_mod]
        have hopt := optφ (F ρ) hf1 x y hcls
        have e3 : b * x + c * y = (b - a) * x + (c - a) * y + a * (x + y) := hpp (x, y)
        have : a * (n + 1) ≤ a * (i + x + y) := Nat.mul_le_mul_left a hlen
        have : a * (K ρ + t) ≤ a * n := Nat.mul_le_mul_left a (by omega)
        nlinarith
  have hinj : Set.InjOn (fun z : (_ : ℕ) × ℕ => psiF b c (G z.1) + a * z.2)
      ↑((Finset.range a).sigma (fun ρ => Finset.range (n + 1 - K ρ))) := by
    rintro ⟨ρ, t⟩ h1 ⟨ρ', t'⟩ h2 heq
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at h1 h2
    simp only at heq
    have hm : ρ = ρ' := by
      have e1 := (hG ρ h1.1).2
      have e2 := (hG ρ' h2.1).2
      rw [← e1, ← e2, ← Nat.add_mul_mod_self_left (psiF b c (G ρ)) a t, heq,
        Nat.add_mul_mod_self_left]
    subst hm
    have : t = t' := by
      have := Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel heq)
      exact this
    subst this
    rfl
  have hcard : hilbert a b c n = ∑ ρ ∈ Finset.range a, (n + 1 - K ρ) := by
    unfold hilbert
    rw [hT, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_sigma]
    simp only [Finset.card_range]
  -- sums
  have hsumK : ∑ ρ ∈ Finset.range a, (n + 1 - K ρ) + ∑ ρ ∈ Finset.range a, K ρ = a * (n + 1) := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ => n + 1)]
    · simp
    · intro ρ hρ
      have := (hK ρ (Finset.mem_range.mp hρ)).2
      omega
  have hbijG : ∑ ρ ∈ Finset.range a, psiF b c (G ρ) = ∑ e ∈ Dset sψ, psiF b c e := by
    apply Finset.sum_nbij G
    · intro ρ hρ; exact (hG ρ (Finset.mem_range.mp hρ)).1
    · intro ρ hρ ρ' hρ' heq
      simp only [Finset.coe_range, Set.mem_Iio] at hρ hρ'
      rw [← (hG ρ hρ).2, ← (hG ρ' hρ').2]
      rw [heq]
    · intro e he
      simp only [Finset.mem_coe] at he
      have hρ : psiF b c e % a < a := Nat.mod_lt _ ha
      refine ⟨psiF b c e % a, by simp [hρ], ?_⟩
      obtain ⟨hg1, hg2⟩ := hG _ hρ
      exact inj a b c sψ hIψ.2.2.2 e (G (psiF b c e % a)) he hg1 (by unfold psiF at hg2 ⊢; rw [hg2])
    · intro ρ _; rfl
  have hbijF : ∑ ρ ∈ Finset.range a, phiF a b c (F ρ) = ∑ e ∈ Dset sφ, phiF a b c e := by
    apply Finset.sum_nbij F
    · intro ρ hρ; exact (hF ρ (Finset.mem_range.mp hρ)).1
    · intro ρ hρ ρ' hρ' heq
      simp only [Finset.coe_range, Set.mem_Iio] at hρ hρ'
      rw [← (hF ρ hρ).2, ← (hF ρ' hρ').2]
      rw [heq]
    · intro e he
      simp only [Finset.mem_coe] at he
      have hρ : psiF b c e % a < a := Nat.mod_lt _ ha
      refine ⟨psiF b c e % a, by simp [hρ], ?_⟩
      obtain ⟨hf1, hf2⟩ := hF _ hρ
      exact inj a b c sφ hIφ.2.2.2 e (F (psiF b c e % a)) he hf1 (by unfold psiF at hf2 ⊢; rw [hf2])
    · intro ρ _; rfl
  have hsplit : ∑ ρ ∈ Finset.range a, psiF b c (G ρ) =
      ∑ ρ ∈ Finset.range a, phiF a b c (F ρ) + a * ∑ ρ ∈ Finset.range a, K ρ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ρ hρ => (hK ρ (Finset.mem_range.mp hρ)).1)
  have hmom : moment b c sψ - moment (b - a) (c - a) sφ = 2 * a * ∑ ρ ∈ Finset.range a, K ρ := by
    rw [moment_eq, moment_eq]
    have e1 : ∑ e ∈ Dset sψ, (b * e.1 + c * e.2) = ∑ e ∈ Dset sψ, psiF b c e := rfl
    have e2 : ∑ e ∈ Dset sφ, ((b - a) * e.1 + (c - a) * e.2) = ∑ e ∈ Dset sφ, phiF a b c e := rfl
    rw [e1, e2, ← hbijG, ← hbijF, hsplit]
    rw [Nat.mul_add, Nat.add_sub_cancel_left]
    ring
  rw [hmom, hcard, Nat.mul_div_cancel_left _ (by omega)]
  exact hsumK

end OMA.W3041d

namespace OMA.W3041d
open OMA.S_mo_191790

theorem slope (a b c v U : ℕ) (hab : a < b) (hbc : b < c) (h : (c - a) * v ≤ (b - a) * U) :
    c * v ≤ b * U := by
  have hvU : v ≤ U := by
    by_contra hlt
    push Not at hlt
    have h1 : (c - a) * (U + 1) ≤ (c - a) * v := Nat.mul_le_mul_left _ hlt
    have h2 : (b - a) * U ≤ (c - a) * U := Nat.mul_le_mul_right _ (by omega)
    have h3 : (c - a) * (U + 1) = (c - a) * U + (c - a) := by ring
    omega
  have hc : c = (c - a) + a := by omega
  have hb : b = (b - a) + a := by omega
  have h4 : a * v ≤ a * U := Nat.mul_le_mul_left _ hvU
  calc c * v = (c - a) * v + a * v := by rw [hc]; simp only [Nat.add_sub_cancel]; ring
    _ ≤ (b - a) * U + a * U := Nat.add_le_add h h4
    _ = b * U := by rw [hb]; simp only [Nat.add_sub_cancel]; ring

theorem aux : ∀ a b c : ℕ, 0 < a → a < b → b < c → Nat.gcd (Nat.gcd b a) c = 1 →
      (compute a b c).2 ≤ Nat.log 2 a + 2 ∧
      ∀ n : ℕ, a ≤ n + 2 → hilbert a b c n + (compute a b c).1 = a * (n + 1) := by
  intro a b c ha hab hbc hg
  obtain ⟨hI0, hw0, hv0⟩ := start_inv a b c ha hg
  have hα0 : (c - a) * (start a b c).v ≤ (b - a) * (start a b c).U := by rw [hv0]; simp
  obtain ⟨Z1, Z2, Z3, Z4, -, Z6, Z7⟩ := sweep_lemma a b c (b - a) (c - a) (by omega)
    (Nat.log 2 a + 1) (start a b c) hI0 hα0
  obtain ⟨Y1, Y2, Y3, Y4, -, Y6, Y7⟩ := sweep_lemma a b c b c (by omega)
    (Nat.log 2 a + 1) (sweep (b - a) (c - a) (Nat.log 2 a + 1) (start a b c)).2 Z1
    (slope a b c _ _ hab hbc Z2)
  have hcomp : compute a b c =
      ((moment b c (sweep b c (Nat.log 2 a + 1)
          (sweep (b - a) (c - a) (Nat.log 2 a + 1) (start a b c)).2).2 -
        moment (b - a) (c - a) (sweep (b - a) (c - a) (Nat.log 2 a + 1) (start a b c)).2) / (2 * a),
       (sweep (b - a) (c - a) (Nat.log 2 a + 1) (start a b c)).1 +
         (sweep b c (Nat.log 2 a + 1) (sweep (b - a) (c - a) (Nat.log 2 a + 1) (start a b c)).2).1) :=
    rfl
  set z := sweep (b - a) (c - a) (Nat.log 2 a + 1) (start a b c) with hz
  set y := sweep b c (Nat.log 2 a + 1) z.2 with hy
  have hbig : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have hstopz : (b - a) * z.2.w ≤ (c - a) * z.2.H := by
    rcases Z4 with h | h
    · exact h
    · exfalso
      have : 2 ^ (Nat.log 2 a + 1) ≤ 2 ^ (Nat.log 2 a + 1) * (z.2.w + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hstopy : b * y.2.w ≤ c * y.2.H := by
    rcases Y4 with h | h
    · exact h
    · exfalso
      have : 2 ^ (Nat.log 2 a + 1) ≤ 2 ^ (Nat.log 2 a + 1) * (y.2.w + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [hcomp]
  refine ⟨?_, fun n hn => hilbert_formula a b c ha hab hbc z.2 y.2 Z1 Y1 Z2 hstopz Y2 hstopy n hn⟩
  show z.1 + y.1 ≤ Nat.log 2 a + 2
  rcases Nat.eq_zero_or_pos z.1 with h0 | h0
  · omega
  rcases Nat.eq_zero_or_pos y.1 with h1 | h1
  · omega
  have h6 := Z6 h0
  have h7 := Y6 h1
  have h8 : 2 ^ (z.1 - 1) * 2 ^ (y.1 - 1) ≤ 2 ^ (z.1 - 1) * (z.2.w + 1) := by
    apply Nat.mul_le_mul_left
    have : 2 ^ (y.1 - 1) ≤ 2 ^ (y.1 - 1) * (y.2.w + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [← pow_add] at h8
  have h9 : 2 ^ (z.1 - 1 + (y.1 - 1)) ≤ a := by omega
  have := Nat.le_log_of_pow_le (by norm_num) h9
  omega

end OMA.W3041d

theorem OMA.solution : type_of% @OMA.S_mo_191790.main := OMA.W3041d.aux
