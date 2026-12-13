import OMAStatements.S_mo_77614
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_77614

theorem OMA.mo77614_disc_act {R : Type} [CommRing R] (M : Mat2 R) (Q : BinQuad R) :
    (BinQuad.act M Q).disc = (M.det * M.det) * Q.disc := by
  simp only [BinQuad.disc, BinQuad.act, Mat2.det]
  ring

theorem OMA.mo77614_eval_act {R : Type} [CommRing R] (M : Mat2 R) (Q : BinQuad R) (x y : R) :
    (BinQuad.act M Q).eval x y = Q.eval (M.m11 * x + M.m12 * y) (M.m21 * x + M.m22 * y) := by
  simp only [BinQuad.eval, BinQuad.act]
  ring

theorem OMA.mo77614_disc_mod (Q : BinQuad Int) : Q.disc % 4 = 0 ∨ Q.disc % 4 = 1 := by
  simp only [BinQuad.disc]
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' Q.b
  · have h : Q.b * Q.b - 4 * Q.a * Q.c = 4 * (m * m - Q.a * Q.c) := by rw [hm]; ring
    rw [h]; generalize m * m - Q.a * Q.c = t; omega
  · have h : Q.b * Q.b - 4 * Q.a * Q.c = 4 * (m * m + m - Q.a * Q.c) + 1 := by rw [hm]; ring
    rw [h]; generalize m * m + m - Q.a * Q.c = t; omega

theorem OMA.mo77614_hilbert {R : Type} [CommRing R] (H : HilbertSymbol R) (u a b : R) :
    H.sym (u * u * a) b = H.sym a b ∧
    hasseWitt H [u * u * a, b] = hasseWitt H [a, b] ∧
    hasseWitt H [1, -1, a] = xor (H.sym (-1) a) (H.sym 1 (-1)) := by
  have h1 : H.sym (u * u * a) b = H.sym a b := by
    rw [H.sym_mul_L, H.sym_mul_L]; simp
  refine ⟨h1, ?_, ?_⟩
  · simp only [hasseWitt, List.foldr, h1]
  · simp only [hasseWitt, List.foldr, H.sym_one_L]
    cases H.sym (-1) a <;> rfl

theorem OMA.mo77614_q2 (u v : Int) : ¬ (3 * (u * u) + 2 * (u * v) + 4 * (v * v) = 1) := by
  intro h
  have h3 : (3 * u + v) * (3 * u + v) + 11 * (v * v) = 3 := by linear_combination 3 * h
  have hv1 : v < 1 := by nlinarith [mul_self_nonneg (3 * u + v)]
  have hv2 : -1 < v := by nlinarith [mul_self_nonneg (3 * u + v)]
  have hv : v = 0 := by omega
  subst hv
  have : 3 * (u * u) = 1 := by linarith
  generalize u * u = w at this
  omega

theorem OMA.mo77614_witness :
    (∃ (Q1 Q2 : BinQuad Int) (M : Mat2 Int) (c : Int),
      Q1.disc = Q2.disc ∧
      M.det ≠ 0 ∧
      c ≠ 0 ∧
      (∀ u v : Int, Q1.eval (M.m11 * u + M.m12 * v) (M.m21 * u + M.m22 * v) =
        (c * c) * Q2.eval u v) ∧
      (∃ x y : Int, Q1.eval x y = 1) ∧
      (¬ ∃ u v : Int, Q2.eval u v = 1) ∧
      ¬ BinQuad.Equiv Q1 Q2) := by
  have hQ2 : ¬ ∃ u v : Int, (⟨3, 2, 4⟩ : BinQuad Int).eval u v = 1 := by
    rintro ⟨u, v, h⟩
    exact OMA.mo77614_q2 u v (by simpa [BinQuad.eval] using h)
  refine ⟨⟨1, 0, 11⟩, ⟨3, 2, 4⟩, ⟨3, -10, 3, 2⟩, 6, ?_, ?_, ?_, ?_, ⟨1, 0, ?_⟩, hQ2, ?_⟩
  · simp [BinQuad.disc]
  · simp [Mat2.det]
  · norm_num
  · intro u v; simp only [BinQuad.eval]; ring
  · simp [BinQuad.eval]
  · rintro ⟨M, hdet, hM⟩
    apply hQ2
    refine ⟨M.det * M.m22, -(M.det * M.m21), ?_⟩
    rw [← hM, OMA.mo77614_eval_act]
    have e1 : M.m11 * (M.det * M.m22) + M.m12 * -(M.det * M.m21) = 1 := by
      rw [← hdet]; simp only [Mat2.det]; ring
    have e2 : M.m21 * (M.det * M.m22) + M.m22 * -(M.det * M.m21) = 0 := by ring
    rw [e1, e2]
    simp [BinQuad.eval]

theorem OMA.mo77614_uniq (p : Nat) (hp : 1 < p) (k : Nat) :
    ∀ (k' : Nat) (u u' : Int), ((p : Int) ^ k) * u = ((p : Int) ^ k') * u' →
      ¬ ((p : Int) ∣ u) → ¬ ((p : Int) ∣ u') → k' = k ∧ u' = u := by
  have hp0 : (p : Int) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  induction k with
  | zero =>
    intro k' u u' h hu hu'
    cases k' with
    | zero => simp at h; exact ⟨rfl, h.symm⟩
    | succ j =>
      exfalso; apply hu
      simp at h; rw [h, pow_succ]
      exact ⟨(p : Int) ^ j * u', by ring⟩
  | succ j ih =>
    intro k' u u' h hu hu'
    cases k' with
    | zero =>
      exfalso; apply hu'
      simp at h; rw [← h, pow_succ]
      exact ⟨(p : Int) ^ j * u, by ring⟩
    | succ j' =>
      have h' : (p : Int) ^ j * u = (p : Int) ^ j' * u' := by
        apply mul_left_cancel₀ hp0
        calc (p : Int) * ((p : Int) ^ j * u) = (p : Int) ^ (j + 1) * u := by ring
          _ = (p : Int) ^ (j' + 1) * u' := h
          _ = (p : Int) * ((p : Int) ^ j' * u') := by ring
      obtain ⟨h1, h2⟩ := ih j' u u' h' hu hu'
      exact ⟨by omega, h2⟩

theorem OMA.mo77614_exists (p : Nat) (hp : 1 < p) :
    ∀ (N : Nat) (n : Int), n.natAbs = N → n ≠ 0 →
      ∃ (k : Nat) (u : Int), n = ((p : Int) ^ k) * u ∧ ¬ ((p : Int) ∣ u) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n hN hn
    by_cases hd : (p : Int) ∣ n
    · obtain ⟨m, hm⟩ := hd
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hn hm
      have hlt : m.natAbs < N := by
        rw [← hN, hm, Int.natAbs_mul]
        have : 1 < (p : Int).natAbs := by simpa using hp
        have : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
        nlinarith
      obtain ⟨k, u, hk, hu⟩ := ih _ hlt m rfl hm0
      exact ⟨k + 1, u, by rw [hm, hk]; ring, hu⟩
    · exact ⟨0, n, by simp, hd⟩

theorem OMA.mo77614_padic (p : Nat) (hp : 1 < p) (n : Int) (hn : n ≠ 0) :
      ∃ (k : Nat) (u : Int), n = (Int.ofNat (p ^ k)) * u ∧ ¬ ((Int.ofNat p) ∣ u) ∧
        ∀ (k' : Nat) (u' : Int),
          n = (Int.ofNat (p ^ k')) * u' → ¬ ((Int.ofNat p) ∣ u') → k' = k ∧ u' = u := by
  simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
  obtain ⟨k, u, hk, hu⟩ := OMA.mo77614_exists p hp _ n rfl hn
  refine ⟨k, u, hk, hu, fun k' u' h' hu' => ?_⟩
  exact OMA.mo77614_uniq p hp k k' u u' (hk ▸ h') hu hu'

theorem OMA.solution : type_of% @OMA.S_mo_77614.main := by
  refine ⟨?_, ?_, ?_, ?_, OMA.mo77614_witness, ?_⟩
  · intro R _ M Q; exact OMA.mo77614_disc_act M Q
  · intro R _ Q1 Q2 ⟨M, hdet, hM⟩
    rw [← hM, OMA.mo77614_disc_act, hdet, one_mul]
  · exact OMA.mo77614_disc_mod
  · intro R _ H u a b; exact OMA.mo77614_hilbert H u a b
  · intro p hp n hn; exact OMA.mo77614_padic p hp n hn
