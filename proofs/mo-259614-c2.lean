import OMAStatements.S_mo_259614_c2
import Mathlib

namespace FermatMT
open OMA.S_mo_259614_c2

lemma val_neg_add {d : ℕ} [NeZero d] (x : ZMod d) (h : x ≠ 0) : (-x).val + x.val = d := by
  rw [ZMod.neg_val, if_neg h]
  have := ZMod.val_lt x
  omega

lemma sum_cases {d : ℕ} [NeZero d] (x y z : ZMod d) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x + y + z = 0) : x.val + y.val + z.val = d ∨ x.val + y.val + z.val = 2 * d := by
  have hd : d ∣ x.val + y.val + z.val := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    simpa [ZMod.natCast_zmod_val] using h
  obtain ⟨k, hk⟩ := hd
  have h1 := ZMod.val_lt x
  have h2 := ZMod.val_lt y
  have h3 := ZMod.val_lt z
  have h4 : 0 < x.val := ZMod.val_pos.mpr hx
  have hk3 : k < 3 := by by_contra hh; nlinarith [Nat.mul_le_mul_left d (not_lt.mp hh)]
  interval_cases k <;> omega

lemma unit_mul_ne {d : ℕ} (u : (ZMod d)ˣ) {a : ZMod d} (ha : a ≠ 0) : (u * a : ZMod d) ≠ 0 := by
  simpa using ha

lemma cm_formula {d : ℕ} [NeZero d] (a b c : ZMod d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a + b + c = 0) (u : (ZMod d)ˣ) :
    (d : ℤ) * cmType d a b c u =
      2 * d - ((u * a : ZMod d).val + (u * b : ZMod d).val + (u * c : ZMod d).val : ℤ) := by
  have hs := sum_cases (u * a : ZMod d) (u * b) (u * c) (unit_mul_ne u ha) (unit_mul_ne u hb)
    (unit_mul_ne u hc) (by rw [← mul_add, ← mul_add, h, mul_zero])
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  unfold cmType
  split_ifs with h1
  · have h1' : ((u * a : ZMod d).val + (u * b : ZMod d).val + (u * c : ZMod d).val : ℤ) = d := by
      exact_mod_cast h1
    rw [h1']; ring
  · have h1' : ((u * a : ZMod d).val + (u * b : ZMod d).val + (u * c : ZMod d).val : ℤ) = 2 * d := by
      exact_mod_cast hs.resolve_left h1
    rw [h1']; ring

lemma cm_add_neg {d : ℕ} [NeZero d] (a b c : ZMod d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a + b + c = 0) (u : (ZMod d)ˣ) : cmType d a b c u + cmType d a b c (-u) = 1 := by
  have h1 := cm_formula a b c ha hb hc h u
  have h2 := cm_formula a b c ha hb hc h (-u)
  have ea := val_neg_add _ (unit_mul_ne u ha)
  have eb := val_neg_add _ (unit_mul_ne u hb)
  have ec := val_neg_add _ (unit_mul_ne u hc)
  simp only [Units.val_neg, neg_mul] at h2
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne d
  apply mul_left_cancel₀ hd
  zify at ea eb ec
  rw [mul_add, h1, h2]; linarith

lemma le_serre (d : ℕ) [NeZero d] : fermatLattice d ≤ serreLattice d := by
  unfold fermatLattice
  rw [AddSubgroup.closure_le]
  rintro f ⟨a, b, c, ha, hb, hc, h, rfl⟩ u v
  rw [cm_add_neg a b c ha hb hc h, cm_add_neg a b c ha hb hc h]

/-- `delta 1 - delta (-1)` -/
def del (d : ℕ) (u : (ZMod d)ˣ) : ℤ := (if (u : ZMod d) = 1 then 1 else 0) - (if (u : ZMod d) = -1 then 1 else 0)

lemma translate {d : ℕ} (v : (ZMod d)ˣ) {f : (ZMod d)ˣ → ℤ} (hf : f ∈ fermatLattice d) :
    (fun u => f (u * v)) ∈ fermatLattice d := by
  unfold fermatLattice at hf
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨a, b, c, ha, hb, hc, h, rfl⟩ := hf
    refine AddSubgroup.subset_closure ⟨v * a, v * b, v * c, unit_mul_ne v ha, unit_mul_ne v hb,
      unit_mul_ne v hc, by rw [← mul_add, ← mul_add, h, mul_zero], ?_⟩
    funext u
    simp only [cmType, Units.val_mul, mul_assoc]
  | zero => exact zero_mem _
  | add f g _ _ h1 h2 => exact add_mem h1 h2
  | neg f _ h1 => exact neg_mem h1

lemma eq_of_cert {d : ℕ} [NeZero d] (hodd : d % 2 = 1) (h1 : 1 < d)
    (a b c : ZMod d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a + b + c = 0)
    (hdel : del d ∈ fermatLattice d) : fermatLattice d = serreLattice d := by
  have : Fact (1 < d) := ⟨h1⟩
  apply le_antisymm (le_serre d)
  intro f hf
  have h0 : cmType d a b c ∈ fermatLattice d :=
    AddSubgroup.subset_closure ⟨a, b, c, ha, hb, hc, h, rfl⟩
  set k := f 1 + f (-1) with hk
  let g : (ZMod d)ˣ → ℤ := f - k • cmType d a b c
  have hg : ∀ u, g (-u) = - g u := by
    intro u
    have e1 := hf u 1
    have e2 := cm_add_neg a b c ha hb hc h u
    have e3 : k * cmType d a b c u + k * cmType d a b c (-u) = k := by rw [← mul_add, e2, mul_one]
    simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hgm : g = ∑ v : (ZMod d)ˣ, (if 2 * (v : ZMod d).val < d then g v else 0) •
      (fun u => del d (u * v⁻¹)) := by
    funext u
    rw [Finset.sum_apply]
    have hdu : ∀ v : (ZMod d)ˣ, del d (u * v⁻¹) = (if v = u then 1 else 0) - (if v = -u then 1 else 0) := by
      intro v
      have t1 : ((u * v⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 ↔ v = u := by
        rw [← Units.val_one, Units.val_inj, mul_inv_eq_one, eq_comm]
      have t2 : ((u * v⁻¹ : (ZMod d)ˣ) : ZMod d) = -1 ↔ v = -u := by
        rw [← Units.val_one, ← Units.val_neg, Units.val_inj, mul_inv_eq_iff_eq_mul, neg_one_mul]
        exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
      simp only [del, t1, t2]
    simp only [Pi.smul_apply, smul_eq_mul, hdu, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hg]
    have hv := val_neg_add (u : ZMod d) u.ne_zero
    rw [Units.val_neg]
    split_ifs <;> first | omega | ring
  have : f = g + k • cmType d a b c := by simp [g]
  rw [this]
  refine add_mem ?_ (zsmul_mem h0 k)
  rw [hgm]
  exact sum_mem fun v _ => zsmul_mem (translate v⁻¹ hdel) _

lemma del_of {p : ℕ} (hp : p.Prime) (a b c a' b' c' : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a + b + c = 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hc' : c' ≠ 0) (h' : a' + b' + c' = 0)
    (hx : ∀ x : ZMod p, x ≠ 0 → ((if x = 1 then 1 else 0) - (if x = -1 then 1 else 0) : ℤ) =
      (if (x * a).val + (x * b).val + (x * c).val = p then 1 else 0) -
      (if (x * a').val + (x * b').val + (x * c').val = p then 1 else 0)) :
    fermatLattice p = serreLattice p ∨ p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases (Fact.out : p.Prime).eq_two_or_odd with h2 | h2
  · exact Or.inr h2
  left
  refine eq_of_cert h2 (Fact.out : p.Prime).one_lt a b c ha hb hc h ?_
  have : del p = cmType p a b c - cmType p a' b' c' := by
    funext u
    exact hx u u.ne_zero
  rw [this]
  exact sub_mem (AddSubgroup.subset_closure ⟨a, b, c, ha, hb, hc, h, rfl⟩)
    (AddSubgroup.subset_closure ⟨a', b', c', ha', hb', hc', h', rfl⟩)

lemma small (p : ℕ) (hp : p ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ)) :
    fermatLattice p = serreLattice p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (del_of (p := 3) (by norm_num) 1 1 (-2) 2 2 (-4) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)).resolve_right (by norm_num)
  · exact (del_of (p := 5) (by norm_num) 1 2 (-3) 2 4 (-6) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)).resolve_right (by norm_num)
  · exact (del_of (p := 7) (by norm_num) 1 3 (-4) 3 5 (-8) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)).resolve_right (by norm_num)
  · exact (del_of (p := 11) (by norm_num) 3 3 (-6) 3 9 (-12) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)).resolve_right (by norm_num)
  · exact (del_of (p := 13) (by norm_num) 1 3 (-4) 8 9 (-17) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)).resolve_right (by norm_num)
  · exact (del_of (p := 17) (by norm_num) 3 5 (-8) 9 10 (-19) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)).resolve_right (by norm_num)
  · exact (del_of (p := 19) (by norm_num) 3 5 (-8) 11 12 (-23) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)).resolve_right (by norm_num)

section big
variable (p : ℕ) [Fact p.Prime]

/-- pairing with the quadratic character -/
def pair (f : (ZMod p)ˣ → ℤ) : ℤ := ∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) u * f u

def T : ℤ := ∑ x : ZMod p, quadraticChar (ZMod p) x * (x.val : ℤ)

lemma T_units : T p = ∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) u * ((u : ZMod p).val : ℤ) := by
  unfold T
  symm
  apply Finset.sum_of_injOn (fun u : (ZMod p)ˣ => (u : ZMod p))
  · intro a _ b _ h; exact Units.ext h
  · intro a _; simp
  · intro x _ hx
    have : x = 0 := by
      by_contra h
      exact hx ⟨Units.mk0 x h, by simp, rfl⟩
    subst this; simp
  · intro u _; rfl

lemma chi_neg (hp : p % 4 = 3) (x : ZMod p) : quadraticChar (ZMod p) (-x) = - quadraticChar (ZMod p) x := by
  have h1 : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; omega), ZMod.card]
    exact ZMod.χ₄_nat_three_mod_four hp
  rw [← neg_one_mul, map_mul, h1, neg_one_mul]

lemma sum_chi (hp : p % 4 = 3) : ∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) u = 0 := by
  have : ∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) u = ∑ u : (ZMod p)ˣ, - quadraticChar (ZMod p) u := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod p)ˣ)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [chi_neg p hp]
  rw [Finset.sum_neg_distrib] at this
  omega

lemma chi_sq (u : (ZMod p)ˣ) : quadraticChar (ZMod p) u * quadraticChar (ZMod p) u = 1 := by
  rw [← sq]; exact quadraticChar_sq_one u.ne_zero

lemma shift (a : (ZMod p)ˣ) : ∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) u * ((u * a : ZMod p).val : ℤ)
    = quadraticChar (ZMod p) a * T p := by
  rw [T_units, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight a)
    (fun u => quadraticChar (ZMod p) a * (quadraticChar (ZMod p) u * ((u : ZMod p).val : ℤ)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_mulRight, Units.val_mul, map_mul]
  linear_combination (-(quadraticChar (ZMod p) u * ((u * a : ZMod p).val : ℤ))) * chi_sq p a

lemma pair_dvd (hp : p % 4 = 3) {f : (ZMod p)ˣ → ℤ} (hf : f ∈ fermatLattice p) :
    T p ∣ p * pair p f := by
  unfold fermatLattice at hf
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨a, b, c, ha, hb, hc, h, rfl⟩ := hf
    have e : (p : ℤ) * pair p (cmType p a b c) =
        2 * p * ∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) u
        - (∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) u * ((u * a : ZMod p).val : ℤ)
          + ∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) u * ((u * b : ZMod p).val : ℤ)
          + ∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) u * ((u * c : ZMod p).val : ℤ)) := by
      unfold pair
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      linear_combination quadraticChar (ZMod p) u * cm_formula a b c ha hb hc h u
    have sa := shift p (Units.mk0 a ha)
    have sb := shift p (Units.mk0 b hb)
    have sc := shift p (Units.mk0 c hc)
    simp only [Units.val_mk0] at sa sb sc
    rw [e, sum_chi p hp, sa, sb, sc]
    exact ⟨-(quadraticChar (ZMod p) a + quadraticChar (ZMod p) b + quadraticChar (ZMod p) c), by ring⟩
  | zero => simp [pair]
  | add f g _ _ h1 h2 =>
    have : pair p (f + g) = pair p f + pair p g := by
      simp [pair, mul_add, Finset.sum_add_distrib]
    rw [this, mul_add]; exact dvd_add h1 h2
  | neg f _ h1 =>
    have : pair p (-f) = - pair p f := by simp [pair]
    rw [this, mul_neg]; exact (dvd_neg).mpr h1

lemma chi_cases (u : (ZMod p)ˣ) : quadraticChar (ZMod p) u = 1 ∨ quadraticChar (ZMod p) u = -1 :=
  quadraticChar_dichotomy u.ne_zero

lemma witness (hp : p % 4 = 3) : ∃ f ∈ serreLattice p, pair p f = 1 := by
  have hpr : p.Prime := Fact.out
  have : Fact (2 < p) := ⟨by omega⟩
  have hne : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  let r : (ZMod p)ˣ → ℤ := fun u => if quadraticChar (ZMod p) u = 1 then 1 else 0
  have hr : r ∈ serreLattice p := by
    have : ∀ u, r u + r (-u) = 1 := by
      intro u
      simp only [r, Units.val_neg, chi_neg p hp]
      rcases chi_cases p u with h | h <;> simp [h]
    intro u v; rw [this, this]
  have hd : del p ∈ serreLattice p := by
    have : ∀ u, del p u + del p (-u) = 0 := by
      intro u
      simp only [del, Units.val_neg, neg_eq_iff_eq_neg, neg_neg]; ring
    intro u v; rw [this, this]
  have h1 : 2 * pair p r = p - 1 := by
    have : 2 * pair p r = ∑ u : (ZMod p)ˣ, ((1:ℤ) + quadraticChar (ZMod p) u) := by
      unfold pair; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [r]
      rcases chi_cases p u with h | h <;> simp [h]
    rw [this, Finset.sum_add_distrib, sum_chi p hp]
    simp [ZMod.card_units_eq_totient, Nat.totient_prime hpr, Nat.cast_sub hpr.one_le]
  have h2 : pair p (del p) = 2 := by
    have e : ∀ u : (ZMod p)ˣ, quadraticChar (ZMod p) u * del p u =
        (if u = 1 then 1 else 0) + (if u = -1 then 1 else 0) := by
      intro u
      have t1 : (u : ZMod p) = 1 ↔ u = 1 := by rw [← Units.val_one, Units.val_inj]
      have t2 : (u : ZMod p) = -1 ↔ u = -1 := by rw [← Units.val_one, ← Units.val_neg, Units.val_inj]
      simp only [del, t1, t2]
      by_cases a1 : u = 1
      · have : ¬ (1 : (ZMod p)ˣ) = -1 := fun h => hne (by have := congrArg Units.val h; simpa using this.symm)
        subst a1; simp [this]
      · by_cases a2 : u = -1
        · subst a2; simp [a1, chi_neg p hp]
        · simp [a1, a2]
    unfold pair
    rw [Finset.sum_congr rfl (fun u _ => e u), Finset.sum_add_distrib]
    simp
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  refine ⟨r - (m : ℤ) • del p, sub_mem hr (zsmul_mem hd _), ?_⟩
  have : pair p (r - (m : ℤ) • del p) = pair p r - m * pair p (del p) := by
    unfold pair
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp; ring
  rw [this, h2]
  have : (p : ℤ) = 4 * m + 3 := by exact_mod_cast hm
  omega

lemma big (hp : p % 4 = 3) (hT : (p : ℤ) < |T p|) : fermatLattice p ≠ serreLattice p := by
  intro h
  obtain ⟨f, hf, h1⟩ := witness p hp
  rw [← h] at hf
  have := pair_dvd p hp hf
  rw [h1, mul_one] at this
  have h2 := Int.le_of_dvd (by exact_mod_cast (Fact.out : p.Prime).pos) ((abs_dvd _ _).mpr this)
  omega
end big

instance f23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

lemma T23 : ((23 : ℕ) : ℤ) < |T 23| := by
  unfold T
  decide +kernel

end FermatMT

open FermatMT in
theorem OMA.solution : type_of% @OMA.S_mo_259614_c2.main := by
  refine ⟨fun d hd => ?_, small, fun p _ hp hT => big p hp hT, ?_⟩
  · have : NeZero d := ⟨hd.ne'⟩
    exact le_serre d
  · exact big 23 (by norm_num) T23
