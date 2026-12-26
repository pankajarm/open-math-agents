import OMAStatements.S_mo_489889
import Mathlib

namespace OMA_H_S
open OMA.S_mo_489889

def mul (g p : Pt) : Pt := (g.1*p.1 - g.2*p.2, g.1*p.2 + g.2*p.1 + g.2*p.2)

lemma nmul (g p : Pt) : normSq (mul g p) = normSq g * normSq p := by
  simp only [normSq, mul]; ring

lemma det_mul (g u v : Pt) : det (mul g u) (mul g v) = normSq g * det u v := by
  simp only [normSq, mul, det]; ring

lemma period_mul (g u v m : Pt) : period (mul g u) (mul g v) m = mul g (period u v m) := by
  simp only [period, mul, Prod.mk.injEq]; constructor <;> ring

lemma norm_pos (p : Pt) (h : p ≠ 0) : 0 < normSq p := by
  unfold normSq
  have h' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (Prod.ext hc.1 hc.2)
  rcases h' with h1 | h1
  · have := mul_self_pos.mpr h1
    nlinarith [sq_nonneg (p.1 + 2*p.2)]
  · have := mul_self_pos.mpr h1
    nlinarith [sq_nonneg (2*p.1 + p.2)]

lemma norm_zero : normSq (0 : Pt) = 0 := by simp [normSq]

lemma fits_mul {x y : ℝ} {u v g : Pt} (h : Fits x y u v) (hg : g ≠ 0) :
    Fits x y (mul g u) (mul g v) := by
  obtain ⟨hu, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    have := nmul g u
    rw [hc, norm_zero] at this
    have := mul_pos (norm_pos g hg) (norm_pos u hu)
    omega
  · simp only [mul]; push_cast; rw [h1, h2]; ring
  · simp only [mul]; push_cast; rw [h1, h2]; ring

lemma round_aux (s N : ℤ) (hN : 0 < N) : ∃ g : ℤ, 4 * (s - g*N)^2 ≤ N^2 := by
  refine ⟨(2*s+N)/(2*N), ?_⟩
  have h1 := Int.emod_add_mul_ediv (2*s+N) (2*N)
  have h2 := Int.emod_nonneg (2*s+N) (show (2*N) ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2*s+N) (show 0 < 2*N by omega)
  generalize (2*s+N)/(2*N) = g at *
  generalize (2*s+N)%(2*N) = r at *
  have e : 2 * (s - g*N) = r - N := by linear_combination -h1
  have : (2 * (s - g*N))^2 ≤ N^2 := by
    rw [e]; exact sq_le_sq' (by omega) (by omega)
  linarith

lemma divides {x y : ℝ} {u v : Pt} (h : PrimitivePair x y u v) (p q : Pt) (hf : Fits x y p q) :
    ∃ g, g ≠ 0 ∧ p = mul g u ∧ q = mul g v := by
  obtain ⟨⟨hu, h1, h2⟩, hmin⟩ := h
  have hN := norm_pos u hu
  set c : Pt := (u.1 + u.2, -u.2) with hc
  have hcu : normSq c = normSq u := by simp only [normSq, hc]; ring
  obtain ⟨g1, hg1⟩ := round_aux (mul p c).1 (normSq u) hN
  obtain ⟨g2, hg2⟩ := round_aux (mul p c).2 (normSq u) hN
  set g : Pt := (g1, g2) with hg
  set r : Pt := p - mul g u with hr
  have key : mul r c = ((mul p c).1 - g1 * normSq u, (mul p c).2 - g2 * normSq u) := by
    simp only [mul, hr, hg, hc, normSq, Prod.fst_sub, Prod.snd_sub, Prod.mk.injEq]
    constructor <;> ring
  have hlt : normSq r < normSq u := by
    have e := nmul r c
    rw [key, hcu] at e
    have : normSq ((mul p c).1 - g1 * normSq u, (mul p c).2 - g2 * normSq u) < normSq u * normSq u := by
      generalize (mul p c).1 - g1 * normSq u = a at *
      generalize (mul p c).2 - g2 * normSq u = b at *
      change a^2 + a*b + b^2 < _
      nlinarith [sq_nonneg (a-b), mul_pos hN hN]
    rw [e] at this
    exact lt_of_mul_lt_mul_right this hN.le
  have r1 : ((q - mul g v).1 : ℝ) = x * r.1 - y * r.2 := by
    simp only [hr, mul, Prod.fst_sub, Prod.snd_sub]; push_cast
    rw [hf.2.1, h1, h2]; ring
  have r2 : ((q - mul g v).2 : ℝ) = y * r.1 + (x+y) * r.2 := by
    simp only [hr, mul, Prod.fst_sub, Prod.snd_sub]; push_cast
    rw [hf.2.2, h1, h2]; ring
  have hr0 : r = 0 := by
    by_contra hne
    have := hmin r (q - mul g v) ⟨hne, r1, r2⟩
    omega
  have hp : p = mul g u := sub_eq_zero.mp hr0
  have hq : q - mul g v = 0 := by
    rw [hr0] at r1 r2
    simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, sub_zero, add_zero] at r1 r2
    exact Prod.ext (by exact_mod_cast r1) (by exact_mod_cast r2)
  refine ⟨g, ?_, hp, sub_eq_zero.mp hq⟩
  intro h0
  apply hf.1
  rw [hp, h0]; simp [mul]

lemma star_diff : ∀ a ∈ OMA.S_mo_489889.star, ∀ b ∈ OMA.S_mo_489889.star, a ≠ b →
    normSq (a-b) = 1 ∨ normSq (a-b) = 3 ∨ normSq (a-b) = 4 := by
  unfold OMA.S_mo_489889.star normSq; decide

lemma bounds (z : Pt) (h : normSq z ≤ 6) : -3 ≤ z.1 ∧ z.1 ≤ 3 ∧ -3 ≤ z.2 ∧ z.2 ≤ 3 := by
  unfold normSq at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (z.1 + 2*z.2), sq_nonneg (2*z.1 + z.2)]

lemma small (z : Pt) (h : normSq z ≤ 6) :
    normSq z = 0 ∨ normSq z = 1 ∨ normSq z = 3 ∨ normSq z = 4 := by
  obtain ⟨a, b, c, d⟩ := bounds z h
  obtain ⟨z1, z2⟩ := z
  unfold normSq at *
  simp only at *
  interval_cases z1 <;> interval_cases z2 <;> omega

lemma rep (z : Pt) (h : normSq z = 1 ∨ normSq z = 3 ∨ normSq z = 4) :
    ∃ a ∈ OMA.S_mo_489889.star, ∃ b ∈ OMA.S_mo_489889.star, a ≠ b ∧ a - b = z := by
  have h6 : normSq z ≤ 6 := by omega
  obtain ⟨a, b, c, d⟩ := bounds z h6
  obtain ⟨z1, z2⟩ := z
  unfold normSq at h
  simp only at *
  unfold OMA.S_mo_489889.star
  interval_cases z1 <;> interval_cases z2 <;> first | omega | decide

lemma simp_iff (u v : Pt) : Simplicial u v ↔
    ∀ m, ¬ (normSq (period u v m) = 1 ∨ normSq (period u v m) = 3 ∨ normSq (period u v m) = 4) := by
  constructor
  · intro h m hm
    obtain ⟨a, ha, b, hb, hne, e⟩ := rep _ hm
    exact hne (h a ha b hb m e)
  · intro h a ha b hb m e
    by_contra hne
    have := star_diff a ha b hb hne
    rw [e] at this
    exact h m this

end OMA_H_S

open OMA.S_mo_489889 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_489889.main := by
  classical
  intro x y hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨n, u, v, ⟨hu, h1, h2⟩, -, -⟩
    refine ⟨v.1*(u.1+u.2) + v.2*u.2, v.2*u.1 - v.1*u.2, normSq u, norm_pos u hu, ?_, ?_⟩
    · simp only [normSq]; push_cast; rw [h1, h2]; ring
    · simp only [normSq]; push_cast; rw [h1, h2]; ring
  · rintro ⟨a, b, d, hd, ha, hb⟩
    refine ⟨_, (3*d, 0), (3*a, 3*b), ⟨?_, ?_, ?_⟩, ?_, rfl⟩
    · intro h
      have := congrArg Prod.fst h
      simp at this
      omega
    · push_cast; rw [← ha]; ring
    · push_cast; rw [← hb]; ring
    · intro p hp q hq m e
      have hb : ∀ p ∈ OMA.S_mo_489889.star, -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := by
        unfold OMA.S_mo_489889.star; decide
      have bp := hb p hp
      have bq := hb q hq
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [period, Prod.fst_sub, Prod.snd_sub] at e1 e2
      have f1 : p.1 - q.1 = 3 * (m.1*d + m.2*a) := by rw [e1]; ring
      have f2 : p.2 - q.2 = 3 * (m.2*b) := by rw [e2]; ring
      exact Prod.ext (by omega) (by omega)
  · rintro ⟨u0, v0, h0⟩
    have hbdd : ∃ b : ℤ, ∀ n, (∃ p q, Fits x y p q ∧ n = normSq p) → b ≤ n :=
      ⟨0, by
        rintro n ⟨p, q, hf, rfl⟩
        exact (norm_pos p hf.1).le⟩
    obtain ⟨n, ⟨u, v, hf, rfl⟩, hl⟩ := Int.exists_least_of_bdd hbdd ⟨_, u0, v0, h0, rfl⟩
    exact ⟨u, v, hf, fun p q h => hl _ ⟨p, q, h, rfl⟩⟩
  · intro u v h
    have mk : ∀ g : Pt, g ≠ 0 →
        (∀ m, ¬ (normSq g * normSq (period u v m) = 1 ∨ normSq g * normSq (period u v m) = 3 ∨
          normSq g * normSq (period u v m) = 4)) →
        2 * det u v * normSq g ∈ counts x y := by
      intro g hg hs
      refine ⟨mul g u, mul g v, fits_mul h.1 hg, ?_, ?_⟩
      · rw [simp_iff]
        intro m
        rw [period_mul, nmul]
        exact hs m
      · rw [det_mul]; ring
    have low : ∀ k ∈ counts x y, ∃ g : Pt, g ≠ 0 ∧ k = 2 * det u v * normSq g ∧
        (∀ m, ¬ (normSq g * normSq (period u v m) = 1 ∨ normSq g * normSq (period u v m) = 3 ∨
          normSq g * normSq (period u v m) = 4)) := by
      rintro k ⟨p, q, hf, hs, rfl⟩
      obtain ⟨g, hg, rfl, rfl⟩ := divides h p q hf
      refine ⟨g, hg, by rw [det_mul]; ring, ?_⟩
      intro m
      have := (simp_iff _ _).mp hs m
      rwa [period_mul, nmul] at this
    have hdet : 0 ≤ det u v := by
      obtain ⟨hu, h1, h2⟩ := h.1
      have e : (det u v : ℝ) = y * (normSq u : ℝ) := by
        simp only [det, normSq]; push_cast; rw [h1, h2]; ring
      have : (0:ℝ) ≤ (det u v : ℝ) := by
        rw [e]; exact mul_nonneg hy.le (by exact_mod_cast (norm_pos u hu).le)
      exact_mod_cast this
    have fin : ∀ e : ℤ, (∃ g : Pt, g ≠ 0 ∧ normSq g = e ∧
          ∀ m, ¬ (e * normSq (period u v m) = 1 ∨ e * normSq (period u v m) = 3 ∨
            e * normSq (period u v m) = 4)) →
        (∀ g : Pt, g ≠ 0 →
          (∀ m, ¬ (normSq g * normSq (period u v m) = 1 ∨ normSq g * normSq (period u v m) = 3 ∨
            normSq g * normSq (period u v m) = 4)) → e ≤ normSq g) →
        IsLeast (counts x y) (2 * det u v * e) := by
      rintro e ⟨g, hg, rfl, hs⟩ hl
      refine ⟨mk g hg hs, ?_⟩
      intro k hk
      obtain ⟨g', hg', rfl, hs'⟩ := low k hk
      exact mul_le_mul_of_nonneg_left (hl g' hg' hs') (by omega)
    unfold enlargement
    split_ifs with c1 c3
    · apply fin
      · refine ⟨(2,1), by decide, by decide, fun m => by omega⟩
      · intro g hg hs
        by_contra hc
        have := norm_pos g hg
        have s := small g (by omega)
        obtain ⟨m, hm⟩ := c1
        have := hs m
        rw [hm, mul_one] at this
        omega
    · apply fin
      · refine ⟨(1,1), by decide, by decide, fun m hm => ?_⟩
        have : normSq (period u v m) = 1 := by omega
        exact c1 ⟨m, this⟩
      · intro g hg hs
        by_contra hc
        have := norm_pos g hg
        have s := small g (by omega)
        have g1 : normSq g = 1 := by omega
        rcases c3 with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        · have := hs m
          rw [hm, g1] at this
          omega
    · apply fin
      · refine ⟨(1,0), by decide, by decide, fun m hm => ?_⟩
        rw [one_mul] at hm
        rcases hm with h' | h' | h'
        · exact c1 ⟨m, h'⟩
        · exact c3 (Or.inl ⟨m, h'⟩)
        · exact c3 (Or.inr ⟨m, h'⟩)
      · intro g hg _
        have := norm_pos g hg
        omega
