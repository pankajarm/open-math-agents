import OMAStatements.S_mo_220309
import Mathlib

namespace OMA_H_S
open OMA.S_mo_220309

lemma part1 (X : Type) [PseudoMetricSpace X] (γ : ℝ → X) (L : ℝ) (hL : 0 < L)
    (hg : IsMinimizingSegment γ L) :
      let z := γ (-(L / 2))
      let z' := γ (L / 2)
      (∀ p : X, 0 ≤ excess z z' L p) ∧
      (∀ t ∈ Set.Icc (-(L / 2)) (L / 2),
        excess z z' L (γ t) = 0 ∧ splitCoord z z' (γ t) = t) ∧
      (∀ p q : X, |excess z z' L p - excess z z' L q| ≤ 2 * dist p q) ∧
      (∀ p q : X, |splitCoord z z' p - splitCoord z z' q| ≤ dist p q) ∧
      (∀ p : X,
        dist p z = L / 2 + splitCoord z z' p + excess z z' L p / 2 ∧
        dist p z' = L / 2 - splitCoord z z' p + excess z z' L p / 2) := by
  intro z z'
  have h1 : (-(L/2)) ∈ Set.Icc (-(L / 2)) (L / 2) := ⟨le_refl _, by linarith⟩
  have h2 : (L/2) ∈ Set.Icc (-(L / 2)) (L / 2) := ⟨by linarith, le_refl _⟩
  have hzz : dist z z' = L := by
    have := hg _ h1 _ h2
    rw [this, abs_of_nonpos (by linarith)]; ring
  have key : ∀ p q w : X, |dist p w - dist q w| ≤ dist p q := fun p q w => abs_dist_sub_le p q w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have := dist_triangle_left z z' p
    unfold excess; linarith
  · intro t ht
    have a1 : dist (γ t) z = t + L/2 := by
      rw [hg t ht _ h1, abs_of_nonneg (by linarith [ht.1])]; ring
    have a2 : dist (γ t) z' = L/2 - t := by
      rw [hg t ht _ h2, abs_of_nonpos (by linarith [ht.2])]; ring
    unfold excess splitCoord
    rw [a1, a2]
    constructor <;> ring
  · intro p q
    have c1 := abs_le.1 (key p q z)
    have c2 := abs_le.1 (key p q z')
    unfold excess
    rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  · intro p q
    have c1 := abs_le.1 (key p q z)
    have c2 := abs_le.1 (key p q z')
    unfold splitCoord
    rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  · intro p
    unfold excess splitCoord
    constructor <;> ring

lemma cosh_low (A α : ℝ) (hA : 0 ≤ A) :
    Real.cosh A + Real.sinh A * Real.sinh α ≤ Real.cosh (A + α) := by
  rw [Real.cosh_add]
  have := mul_le_mul_of_nonneg_left (Real.one_le_cosh α) (Real.cosh_pos A).le
  linarith

lemma hyp (A B u v w : ℝ) (hA : 0 < A) (hB : 0 < B) (hE : A + B ≤ u + v)
    (h : Real.sinh B * Real.cosh u + Real.sinh A * Real.cosh v ≤ Real.sinh (A+B) * Real.cosh w) :
    Real.sinh ((u+v-A-B)/2) ≤ Real.sinh (A+B) / (Real.sinh A * Real.sinh B) * Real.sinh (w/2)^2 := by
  have sA := Real.sinh_pos_iff.2 hA
  have sB := Real.sinh_pos_iff.2 hB
  obtain ⟨α, rfl⟩ : ∃ α, u = A + α := ⟨u - A, by ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, v = B + β := ⟨v - B, by ring⟩
  have e : (A + α + (B + β) - A - B)/2 = (α+β)/2 := by ring
  rw [e]
  have hs : 0 ≤ Real.sinh ((α+β)/2) := Real.sinh_nonneg_iff.2 (by linarith)
  have sum : Real.sinh α + Real.sinh β = 2 * Real.sinh ((α+β)/2) * Real.cosh ((α-β)/2) := by
    have x : α = (α+β)/2 + (α-β)/2 := by ring
    have y : β = (α+β)/2 - (α-β)/2 := by ring
    conv_lhs => arg 1; rw [x]
    conv_lhs => arg 2; rw [y]
    rw [Real.sinh_add, Real.sinh_sub]; ring
  have low : 2 * Real.sinh ((α+β)/2) ≤ Real.sinh α + Real.sinh β := by
    rw [sum]
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh ((α-β)/2)) (by linarith : 0 ≤ 2 * Real.sinh ((α+β)/2))
    linarith
  have c1 := mul_le_mul_of_nonneg_left (cosh_low A α hA.le) sB.le
  have c2 := mul_le_mul_of_nonneg_left (cosh_low B β hB.le) sA.le
  have c3 := mul_le_mul_of_nonneg_left low (mul_pos sA sB).le
  have cw : Real.cosh w = 1 + 2 * Real.sinh (w/2)^2 := by
    have x : w = 2 * (w/2) := by ring
    conv_lhs => rw [x]
    rw [Real.cosh_two_mul, Real.cosh_sq]; ring
  have sab := Real.sinh_add A B
  have expand : Real.sinh (A+B) * Real.cosh w
      = Real.sinh A * Real.cosh B + Real.cosh A * Real.sinh B + 2 * (Real.sinh (A+B) * Real.sinh (w/2)^2) := by
    rw [cw, sab]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos sA sB)]
  nlinarith

lemma hypfull (X : Type) [PseudoMetricSpace X] (z z' m p : X) (k a b L : ℝ) (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = L) (he : 0 ≤ excess z z' L p)
    (h : SatisfiesCBBHypComparison k z z' m p a b) :
    Real.sinh (k * excess z z' L p / 2) ≤
          Real.sinh (k * L) / (Real.sinh (k * a) * Real.sinh (k * b)) *
            Real.sinh (k * dist p m / 2) ^ 2 ∧
        excess z z' L p ≤
          2 * Real.sinh (k * L) / (k * Real.sinh (k * a) * Real.sinh (k * b)) *
            Real.sinh (k * dist p m / 2) ^ 2 := by
  unfold SatisfiesCBBHypComparison at h
  have kab : k * (a+b) = k*a + k*b := by ring
  rw [kab] at h
  have hE : k*a + k*b ≤ k * dist p z + k * dist p z' := by
    unfold excess at he
    have := mul_le_mul_of_nonneg_left (show a + b ≤ dist p z + dist p z' by linarith) hk.le
    linarith
  have r := hyp _ _ _ _ _ (mul_pos hk ha) (mul_pos hk hb) hE h
  have e1 : (k * dist p z + k * dist p z' - k*a - k*b)/2 = k * excess z z' L p / 2 := by
    unfold excess; rw [← hab]; ring
  have e2 : k*a + k*b = k * L := by rw [← hab]; ring
  rw [e1, e2] at r
  refine ⟨r, ?_⟩
  have x : k * excess z z' L p / 2 ≤ Real.sinh (k * excess z z' L p / 2) :=
    Real.self_le_sinh_iff.2 (by have := mul_nonneg hk.le he; linarith)
  have y := x.trans r
  have sA := Real.sinh_pos_iff.2 (mul_pos hk ha)
  have sB := Real.sinh_pos_iff.2 (mul_pos hk hb)
  have e3 : 2 * Real.sinh (k * L) / (k * Real.sinh (k * a) * Real.sinh (k * b)) *
            Real.sinh (k * dist p m / 2) ^ 2
      = (Real.sinh (k * L) / (Real.sinh (k * a) * Real.sinh (k * b)) *
            Real.sinh (k * dist p m / 2) ^ 2) * 2 / k := by
    field_simp
  rw [e3, le_div_iff₀ hk]
  linarith

lemma sinh_two (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.sinh x ≤ 2 * x := by
  have a := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have b := Real.add_one_le_exp (-x)
  have a' := (abs_le.1 a).2
  rw [Real.sinh_eq]
  nlinarith

end OMA_H_S

open OMA.S_mo_220309 in
theorem OMA.solution : type_of% @OMA.S_mo_220309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ γ L hL hg
    exact OMA_H_S.part1 X γ L hL hg
  · intro X _ γ L t p hL hg t1 t2 z z' a b
    have ha : 0 < a := by show 0 < L/2 + t; linarith
    have hb : 0 < b := by show 0 < L/2 - t; linarith
    have hab : a + b = L := by show L/2 + t + (L/2 - t) = L; ring
    have he : 0 ≤ excess z z' L p := (OMA_H_S.part1 X γ L hL hg).1 p
    refine ⟨?_, fun k hk h => OMA_H_S.hypfull X z z' (γ t) p k a b L hk ha hb hab he h⟩
    intro h
    unfold SatisfiesCBBZeroComparison at h
    unfold excess
    obtain ⟨α, hα⟩ : ∃ α, dist p z = a + α := ⟨dist p z - a, by ring⟩
    obtain ⟨β, hβ⟩ : ∃ β, dist p z' = b + β := ⟨dist p z' - b, by ring⟩
    rw [hα, hβ] at h ⊢
    rw [le_div_iff₀ (by positivity)]
    rw [hab] at h
    have n1 := mul_nonneg hb.le (sq_nonneg α)
    have n2 := mul_nonneg ha.le (sq_nonneg β)
    rw [← hab] at h ⊢
    nlinarith
  · intro r R η hr hR hη
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 4*r + 64 * R^2/η + 1 := ⟨_, rfl⟩
    have hq : 0 < 64 * R^2/η := by positivity
    have hL : 0 < L := by linarith
    have hN : 0 < L + R + 1 := by linarith
    refine ⟨(1/(L+R+1))^2, L, by positivity, by linarith, ?_⟩
    intro X _ γ hg k t p hk hk2 ht hd h
    have hkN : k ≤ 1/(L+R+1) := by
      have : 0 ≤ 1/(L+R+1) := by positivity
      exact (pow_le_pow_iff_left₀ hk.le this two_ne_zero).1 hk2
    rw [le_div_iff₀ hN] at hkN
    have t' := abs_le.1 ht
    have p1 := OMA_H_S.part1 X γ L hL hg
    have he := p1.1 p
    have ha : 0 < L/2 + t := by linarith [t'.1]
    have hb : 0 < L/2 - t := by linarith [t'.2]
    have hab : (L/2+t) + (L/2-t) = L := by ring
    have H := (OMA_H_S.hypfull X _ _ (γ t) p k _ _ L hk ha hb hab he h).2
    have tI : t ∈ Set.Icc (-(L / 2)) (L / 2) := ⟨by linarith, by linarith⟩
    refine ⟨he, ?_, ?_⟩
    swap
    · have f := p1.2.2.2.1 p (γ t)
      rw [(p1.2.1 t tI).2] at f
      exact f.trans hd
    have d0 : 0 ≤ dist p (γ t) := dist_nonneg
    have kL : k * L ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show L ≤ L + R + 1 by linarith) hk.le
      linarith
    have kd : k * dist p (γ t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show dist p (γ t) ≤ L + R + 1 by linarith) hk.le
      linarith
    have s1 := OMA_H_S.sinh_two (k*L) (by positivity) kL
    have s2 : Real.sinh (k * dist p (γ t) / 2) ≤ k * dist p (γ t) := by
      have := OMA_H_S.sinh_two (k * dist p (γ t) / 2) (by positivity) (by linarith [mul_nonneg hk.le d0])
      linarith
    have s2' : Real.sinh (k * dist p (γ t) / 2) ≤ k * R :=
      s2.trans (mul_le_mul_of_nonneg_left hd hk.le)
    have s20 : 0 ≤ Real.sinh (k * dist p (γ t) / 2) := Real.sinh_nonneg_iff.2 (by positivity)
    have s3 : k * (L/4) ≤ Real.sinh (k * (L/2+t)) := by
      refine le_trans ?_ (Real.self_le_sinh_iff.2 (mul_pos hk ha).le)
      exact mul_le_mul_of_nonneg_left (by linarith [t'.1]) hk.le
    have s4 : k * (L/4) ≤ Real.sinh (k * (L/2-t)) := by
      refine le_trans ?_ (Real.self_le_sinh_iff.2 (mul_pos hk hb).le)
      exact mul_le_mul_of_nonneg_left (by linarith [t'.2]) hk.le
    have q0 : 0 < k * (L/4) := by positivity
    have bound : 2 * Real.sinh (k * L) / (k * Real.sinh (k * (L/2+t)) * Real.sinh (k * (L/2-t))) *
          Real.sinh (k * dist p (γ t) / 2) ^ 2
        ≤ 2 * (2 * (k*L)) / (k * (k*(L/4)) * (k*(L/4))) * (k*R)^2 := by
      have sA := q0.trans_le s3
      have sB := q0.trans_le s4
      gcongr
    have eq : 2 * (2 * (k*L)) / (k * (k*(L/4)) * (k*(L/4))) * (k*R)^2 = 64 * R^2 / L := by
      field_simp
      ring
    refine lt_of_le_of_lt (H.trans (bound.trans_eq eq)) ?_
    rw [div_lt_iff₀ hL]
    have : η * (64 * R^2/η) = 64 * R^2 := by field_simp
    have := mul_lt_mul_of_pos_left (show 64 * R^2/η < L by linarith) hη
    linarith
  · intro L h hL hh e
    have s2 : Real.sqrt ((L / 2) ^ 2 + h ^ 2) ^ 2 = (L / 2) ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
    have s0 := Real.sqrt_nonneg ((L / 2) ^ 2 + h ^ 2)
    have l : L/2 ≤ Real.sqrt ((L / 2) ^ 2 + h ^ 2) := by nlinarith
    have u : Real.sqrt ((L / 2) ^ 2 + h ^ 2) ≤ L/2 + h := by nlinarith [mul_pos hL hh]
    have key : e * (2*L + e) = 4 * h^2 := by
      show (2 * Real.sqrt ((L / 2) ^ 2 + h ^ 2) - L) * (2*L + (2 * Real.sqrt ((L / 2) ^ 2 + h ^ 2) - L)) = _
      linear_combination 4 * s2
    have e0 : 0 ≤ e := by show 0 ≤ 2 * Real.sqrt ((L / 2) ^ 2 + h ^ 2) - L; linarith
    have e1 : e ≤ 2*h := by show 2 * Real.sqrt ((L / 2) ^ 2 + h ^ 2) - L ≤ 2*h; linarith
    constructor
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show 2*L+e ≤ 2*(L+2*h) by linarith) e0]
    · rw [le_div_iff₀ hL]
      nlinarith [sq_nonneg e]
