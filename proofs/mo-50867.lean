import OMAStatements.S_mo_50867
import Mathlib
-- Credit: @pankajarm

namespace OMA.X196w1

open OMA.S_mo_50867

abbrev cr {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (h : IsCommRing R radd rmul rneg rzero rone) : CommRing R :=
  @CommRing.ofMinimalAxioms R ⟨radd⟩ ⟨rmul⟩ ⟨rneg⟩ ⟨rzero⟩ ⟨rone⟩ h.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

theorem pw : ∀ n : Nat, 6 * peterWeylDimSum n = (n + 3) * (n + 2) * (n + 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [peterWeylDimSum, mul_add, pw n]; ring

theorem auxZero (f : Nat → Int) (n : Nat) : ∀ k, polyMulAux f polyZero n k = 0
  | 0 => by simp [polyMulAux, polyZero]
  | k + 1 => by simp [polyMulAux, polyZero, auxZero f n k]

theorem auxZero' (f : Nat → Int) (n : Nat) : ∀ k, polyMulAux polyZero f n k = 0
  | 0 => by simp [polyMulAux, polyZero]
  | k + 1 => by simp [polyMulAux, polyZero, auxZero' f n k]

theorem auxOneL (f : Nat → Int) (n : Nat) : ∀ k, polyMulAux polyOne f n k = f n
  | 0 => by simp [polyMulAux, polyOne]
  | k + 1 => by simp [polyMulAux, polyOne, auxOneL f n k]

theorem auxOneR (f : Nat → Int) (n : Nat) : ∀ k, k ≤ n →
    polyMulAux f polyOne n k = if k = n then f n else 0
  | 0, _ => by
    cases n with
    | zero => simp [polyMulAux, polyOne]
    | succ n => simp [polyMulAux, polyOne]
  | k + 1, hk => by
    rw [polyMulAux, auxOneR f n k (by omega)]
    rcases Nat.lt_or_ge (k + 1) n with h | h
    · obtain ⟨j, hj⟩ : ∃ j, n - (k + 1) = j + 1 := ⟨n - (k + 1) - 1, by omega⟩
      rw [hj]; simp [polyOne]; omega
    · have : k + 1 = n := by omega
      subst this
      simp [polyOne]

theorem mulOneL (f : Nat → Int) (n : Nat) : polyMul polyOne f n = f n := auxOneL f n n
theorem mulOneR (f : Nat → Int) (n : Nat) : polyMul f polyOne n = f n := by
  unfold polyMul; rw [auxOneR f n n le_rfl]; simp

theorem part2 : ((∀ m, polyMul polyOne polyB m = 1 * polyMul polyB polyOne m) ∧
     (∀ m, polyMul polyOne polyZero m = 1 * polyMul polyZero polyOne m) ∧
     (∀ m, polyMul polyB polyOne m = 1 * polyMul polyOne polyB m) ∧
     (∀ m, polyMul polyZero polyOne m = 1 * polyMul polyOne polyZero m) ∧
     (∀ m, polyMul polyOne polyOne m - 1 * polyMul polyB polyZero m = polyOne m) ∧
     polyB 1 ≠ 0) := by
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, by decide⟩
  · rw [mulOneL, mulOneR, one_mul]
  · rw [mulOneL, mulOneR, one_mul]
  · rw [mulOneL, mulOneR, one_mul]
  · rw [mulOneL, mulOneR, one_mul]
  · rw [mulOneL, polyMul, auxZero]; simp

theorem part3 : ((∀ m p, (p.1 = 0 ∨ p.2.2.2 = 0) → pbwSplit (pbwCombine m p) = (m, p)) ∧
     (∀ q, pbwCombine (pbwSplit q).1 (pbwSplit q).2 = q ∧
           ((pbwSplit q).2.1 = 0 ∨ (pbwSplit q).2.2.2.2 = 0)) ∧
     (∀ {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone q qInv : R),
       rone ≠ rzero →
       delta2 radd rmul rneg rzero rone q qInv (basis10 rzero rone ⟨5, by decide⟩)
         ⟨3, by decide⟩ ⟨5, by decide⟩ ≠ rzero)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro m ⟨a, b, c, d⟩ h
    simp only at h
    simp only [pbwSplit, pbwCombine, Prod.mk.injEq]
    simp only [and_true, true_and]
    omega
  · rintro ⟨a, b, c, d⟩
    simp only [pbwSplit, pbwCombine, Prod.mk.injEq]
    simp only [and_true, true_and]
    omega
  · intro R radd rmul rneg rzero rone q qInv h
    simpa [delta2, basis10] using h


theorem dv {R : Type} (rneg : R → R) (rzero rone q : R) :
    det2Vec rneg rzero rone q = fun i => if i.val = 3 then rone else if i.val = 5 then rneg q
      else rzero := by
  funext i; fin_cases i <;> rfl

theorem p4a {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone q qInv : R)
    (h : IsCommRing R radd rmul rneg rzero rone) (hq : rmul q qInv = rone) :
    ((∀ i j : Fin 10,
            delta2 radd rmul rneg rzero rone q qInv (det2Vec rneg rzero rone q) i j =
              rmul (det2Vec rneg rzero rone q i) (det2Vec rneg rzero rone q j)) ∧
         eps2 radd (det2Vec rneg rzero rone q) = rone) := by
  let _ := cr h
  have ea : ∀ x y, radd x y = x + y := fun _ _ => rfl
  have em : ∀ x y, rmul x y = x * y := fun _ _ => rfl
  have en : ∀ x, rneg x = -x := fun _ => rfl
  have ez : rzero = 0 := rfl
  have eo : rone = 1 := rfl
  have es : ∀ x y, rsub radd rneg x y = x - y := fun x y => (sub_eq_add_neg x y).symm
  rw [em, eo] at hq
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [delta2, dv, ea, em, en, ez, eo, es] <;> linear_combination -hq
  · simp [eps2, dv, ea, ez, eo]


theorem p4b {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone q qInv : R)
    (h : IsCommRing R radd rmul rneg rzero rone) (hq : rmul q qInv = rone) :
        (∀ v : Fin 10 → R, harmonicFunctional radd rmul rneg q v = rzero →
          (∀ j : Fin 10,
            harmonicFunctional radd rmul rneg q
              (fun i => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero) ∧
          (∀ i : Fin 10,
            harmonicFunctional radd rmul rneg q
              (fun j => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero)) := by
  let _ := cr h
  have ea : ∀ x y, radd x y = x + y := fun _ _ => rfl
  have em : ∀ x y, rmul x y = x * y := fun _ _ => rfl
  have en : ∀ x, rneg x = -x := fun _ => rfl
  have ez : rzero = 0 := rfl
  have eo : rone = 1 := rfl
  have es : ∀ x y, rsub radd rneg x y = x - y := fun x y => (sub_eq_add_neg x y).symm
  rw [em, eo] at hq
  intro v hv
  replace hv : v 3 - q * v 5 = 0 := hv
  refine ⟨fun j => ?_, fun i => ?_⟩
  · fin_cases j <;> simp [harmonicFunctional, delta2, ea, em, en, ez, eo, es] <;>
      first | (linear_combination hv) | (linear_combination (-q) * hv - v 5 * hq) | (linear_combination -(v 1) * hq) | (linear_combination -(v 2) * hq) | (linear_combination -(v 6) * hq) | (linear_combination -(v 8) * hq)
  · fin_cases i <;> simp [harmonicFunctional, delta2, ea, em, en, ez, eo, es] <;>
      first | (linear_combination hv) | (linear_combination (-q) * hv - v 5 * hq) | (linear_combination -(v 1) * hq) | (linear_combination -(v 2) * hq) | (linear_combination -(v 6) * hq) | (linear_combination -(v 8) * hq)


theorem p4c {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone q : R)
    (h : IsCommRing R radd rmul rneg rzero rone) :
        (∀ inv1q2 : R, rmul inv1q2 (radd rone (rmul q q)) = rone →
          (∀ v : Fin 10 → R,
            let lam := rmul inv1q2 (harmonicFunctional radd rmul rneg q v)
            let w : Fin 10 → R := fun i => rsub radd rneg (v i) (rmul lam (det2Vec rneg rzero rone q i))
            harmonicFunctional radd rmul rneg q w = rzero ∧
            (∀ i : Fin 10, radd (w i) (rmul lam (det2Vec rneg rzero rone q i)) = v i)) ∧
          (let s_ad := rmul inv1q2 q
           let s_bc := inv1q2
           let s_1 := rneg (rmul inv1q2 q)
           let s_vec : Fin 10 → R := fun i =>
             if i = ⟨3, by decide⟩ then s_ad else if i = ⟨5, by decide⟩ then s_bc else rzero
           harmonicFunctional radd rmul rneg q s_vec = rzero ∧
           radd s_1 (eps2 radd s_vec) = rzero ∧
           radd s_1 s_ad = rzero ∧
           radd (rmul q s_ad) s_bc = rone)) := by
  let _ := cr h
  have ea : ∀ x y, radd x y = x + y := fun _ _ => rfl
  have em : ∀ x y, rmul x y = x * y := fun _ _ => rfl
  have en : ∀ x, rneg x = -x := fun _ => rfl
  have ez : rzero = 0 := rfl
  have eo : rone = 1 := rfl
  have es : ∀ x y, rsub radd rneg x y = x - y := fun x y => (sub_eq_add_neg x y).symm
  intro inv hinv
  rw [em, ea, eo, em] at hinv
  refine ⟨fun v => ?_, ?_⟩
  · intro lam w
    refine ⟨?_, fun i => ?_⟩
    · simp only [w, lam, harmonicFunctional, dv, es, em, ea, en, ez, eo]
      simp
      linear_combination (-(v 3 - q * v 5)) * hinv
    · simp only [w, es, ea]
      abel
  · intro s_ad s_bc s_1 s_vec
    simp [s_ad, s_bc, s_1, s_vec, harmonicFunctional, eps2, es, em, ea, en, ez, eo]
    exact ⟨by ring, by linear_combination hinv⟩


theorem p4d {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone q qInv : R)
    (h : IsCommRing R radd rmul rneg rzero rone) (hq : rmul q qInv = rone) :
        (radd rone (rmul q q) = rzero → rone ≠ rzero →
          ¬ ∃ ψ : (Fin 10 → R) → R,
              (∀ u v, ψ (fun i => radd (u i) (v i)) = radd (ψ u) (ψ v)) ∧
              (∀ c u, ψ (fun i => rmul c (u i)) = rmul c (ψ u)) ∧
              ψ (det2Vec rneg rzero rone q) = rone ∧
              (∀ v, ψ v = rzero →
                ∀ i : Fin 10, ψ (fun j => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero)) := by
  let _ := cr h
  have ea : ∀ x y, radd x y = x + y := fun _ _ => rfl
  have em : ∀ x y, rmul x y = x * y := fun _ _ => rfl
  have en : ∀ x, rneg x = -x := fun _ => rfl
  have ez : rzero = 0 := rfl
  have eo : rone = 1 := rfl
  have es : ∀ x y, rsub radd rneg x y = x - y := fun x y => (sub_eq_add_neg x y).symm
  rintro hq2 h10 ⟨ψ, hadd, hsm, hdet, hker⟩
  rw [em, eo] at hq
  rw [ea, em, eo, ez] at hq2
  set e3 : Fin 10 → R := basis10 rzero rone 3 with he3
  set e5 : Fin 10 → R := basis10 rzero rone 5 with he5
  have lin : ∀ f : Fin 10 → R, (∀ i : Fin 10, i.val ≠ 3 → i.val ≠ 5 → f i = 0) →
      ψ f = f 3 * ψ e3 + f 5 * ψ e5 := by
    intro f hf
    have hfe : f = fun i => radd ((fun i => rmul (f 3) (e3 i)) i) ((fun i => rmul (f 5) (e5 i)) i) := by
      funext i
      fin_cases i <;> simp [he3, he5, basis10, ea, em, ez, eo] <;> exact hf _ (by decide) (by decide)
    conv_lhs => rw [hfe]
    rw [hadd, hsm, hsm]
    rfl
  have hd := lin (det2Vec rneg rzero rone q) (fun i h1 h2 => by simp [dv, h1, h2, ez])
  rw [hdet] at hd
  simp [dv, en, eo] at hd
  set u : Fin 10 → R := fun i => radd (e3 i) (rmul (rneg (ψ e3)) (det2Vec rneg rzero rone q i)) with hu
  have hu0 : ψ u = rzero := by
    rw [hu, hadd, hsm, hdet, ea, em, en, eo, ez]
    ring
  have hr := hker u hu0 5
  rw [lin (fun j => delta2 radd rmul rneg rzero rone q qInv u 5 j) (fun i h1 h2 => by
    fin_cases i <;> simp [delta2, hu, dv, he3, basis10, ez, em, ea, en] at h1 h2 ⊢)] at hr
  simp [delta2, hu, dv, he3, basis10, ez, em, ea, en, eo, es] at hr
  have hr' : ψ e3 * q * ψ e3 + (1 + -ψ e3 + (qInv - q) * (ψ e3 * q)) * ψ e5 = 0 := hr
  have hq0 : q = 0 := by
    linear_combination hr' - (ψ e3 * q + q) * hd.symm - ψ e5 * hq2 - ψ e3 * ψ e5 * hq
  exact h10 (by rw [eo, ez]; linear_combination hq2 - q * hq0)

theorem topdeg {V : Type} (vzero : V) (X : Nat → V) (hX : HasFiniteSupport vzero X)
    (h0 : X 0 ≠ vzero) : ∃ d, X d ≠ vzero ∧ ∀ k, d < k → X k = vzero := by
  classical
  obtain ⟨N, hN⟩ := hX
  have hP : ∃ d, ∀ k, d < k → X k = vzero := ⟨N, hN⟩
  refine ⟨Nat.find hP, ?_, Nat.find_spec hP⟩
  intro hx
  rcases hd : Nat.find hP with _ | d'
  · rw [hd] at hx; exact h0 hx
  · apply Nat.find_min hP (show d' < Nat.find hP by omega)
    intro k hk
    rcases Nat.lt_or_ge (d' + 1) k with h | h
    · have := Nat.find_spec hP k (by omega); exact this
    · have : k = Nat.find hP := by omega
      rw [this]; exact hx

theorem part1 {R V : Type}
    (radd rmul : R → R → R) (rneg : R → R) (rzero rone q : R)
    (vzero : V) (vadd : V → V → V) (vneg : V → V) (smul : R → V → V)
    (gmul : (Nat → V) → (Nat → V) → (Nat → V))
    (gone : Nat → V) (c0 : (Nat → V) → R)
    (hR : IsIntegralDomain R radd rmul rneg rzero rone) (hq : q ≠ rone)
    (hG : IsConnectedGradedDomain radd rmul rneg rzero rone vzero vadd vneg smul gmul gone c0)
    (A B C D : Nat → V)
    (fA : HasFiniteSupport vzero A) (fB : HasFiniteSupport vzero B)
    (fC : HasFiniteSupport vzero C) (fD : HasFiniteSupport vzero D)
    (h1 : ∀ m, gmul A B m = smul q (gmul B A m))
    (h2 : ∀ m, gmul A C m = smul q (gmul C A m))
    (h3 : ∀ m, gmul B D m = smul q (gmul D B m))
    (h4 : ∀ m, gmul C D m = smul q (gmul D C m))
    (h5 : ∀ m, vadd (gmul A D m) (vneg (smul q (gmul B C m))) = gone m) :
    (∀ m, 1 ≤ m → A m = vzero ∧ B m = vzero ∧ C m = vzero ∧ D m = vzero) ∧
        (((∀ m, B m = vzero) ∧ (∀ m, C m = vzero) ∧ rmul (c0 A) (c0 D) = rone) ∨
         ((∀ m, A m = vzero) ∧ (∀ m, D m = vzero) ∧
           rneg (rmul q (rmul (c0 B) (c0 C))) = rone)) := by
  obtain ⟨hcr, h10, hdom⟩ := hR
  obtain ⟨g1, g2, g3, s1, s2, s3, s4, tf, c0one, gone0, c0zero, c0mul, c0smul, c0add, c0neg,
    low1, low2, zr, zl, top⟩ := hG
  let _ := cr hcr
  let _ : AddGroup V := @AddGroup.ofLeftAxioms V ⟨vadd⟩ ⟨vneg⟩ ⟨vzero⟩ g3 g1 g2
  have hq' : q ≠ 1 := hq
  have h10' : (1 : R) ≠ 0 := h10
  have hdom' : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0 := hdom
  have sm0 : ∀ v, smul rzero v = vzero := by
    intro v
    have e := s1 rzero rzero v
    have e2 : radd rzero rzero = rzero := add_zero (0 : R)
    rw [e2] at e
    exact (left_eq_add (a := smul rzero v) (b := smul rzero v)).mp e
  have smz : ∀ r, smul r vzero = vzero := by
    intro r
    have e := s2 r rzero vzero
    have e2 : rmul r rzero = rzero := mul_zero r
    rw [e2, sm0] at e
    exact e.symm
  -- vanishing lemma
  have vanish : ∀ (c : R) (Y : Nat → V), c ≠ rzero →
      (∀ m, (∀ k, k < m → Y k = vzero) → smul c (Y m) = smul q (smul c (Y m))) →
      ∀ m, Y m = vzero := by
    intro c Y hc hrel m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have w := hrel m ih
      have e : smul (radd rone (rneg q)) (smul c (Y m)) = vzero := by
        rw [s1, s3, s4, ← w]
        exact add_neg_cancel (smul c (Y m))
      rw [← s2] at e
      rcases tf _ _ e with e' | e'
      · rcases hdom _ _ e' with e'' | e''
        · exfalso; apply hq'
          have e3 : (1 : R) + -q = 0 := e''
          linear_combination -e3
        · exact absurd e'' hc
      · exact e'
  -- c0 relations
  have prod : ∀ x y : Nat → V, (∀ m, gmul x y m = smul q (gmul y x m)) →
      c0 x = 0 ∨ c0 y = 0 := by
    intro x y hxy
    have e := congrArg c0 (funext hxy)
    rw [c0smul q (gmul y x), c0mul, c0mul] at e
    have e' : c0 x * c0 y = q * (c0 y * c0 x) := e
    have e2 : (1 - q) * (c0 x * c0 y) = 0 := by linear_combination e'
    rcases hdom' _ _ e2 with e3 | e3
    · exact absurd (by linear_combination -e3) hq'
    · exact hdom' _ _ e3
  have hdet0 : c0 A * c0 D + -(q * (c0 B * c0 C)) = 1 := by
    have e := congrArg c0 (funext h5)
    have ea : c0 (fun m => vadd (gmul A D m) (vneg (smul q (gmul B C m)))) =
        radd (c0 (gmul A D)) (c0 (fun m => vneg (smul q (gmul B C m)))) := c0add _ _
    have en : c0 (fun m => vneg (smul q (gmul B C m))) =
        rneg (c0 (fun m => smul q (gmul B C m))) := c0neg _
    rw [ea, en, c0smul q (gmul B C), c0mul, c0mul, c0one] at e
    exact e
  have nz : ∀ X : Nat → V, c0 X ≠ 0 → X 0 ≠ vzero := fun X h hx => h ((c0zero X).mpr hx)
  by_cases ha : c0 A = 0
  · -- case 2: A = D = 0
    have hb : c0 B ≠ 0 := by
      intro hb; rw [ha, hb] at hdet0; apply h10'; linear_combination -hdet0
    have hc : c0 C ≠ 0 := by
      intro hc; rw [ha, hc] at hdet0; apply h10'; linear_combination -hdet0
    have hqz : q ≠ 0 := by
      intro hq0; rw [ha, hq0] at hdet0; apply h10'; linear_combination -hdet0
    have hd : c0 D = 0 := (prod B D h3).resolve_left hb
    have hA : ∀ m, A m = vzero := vanish (c0 B) A hb (fun m hk => by
      exact (low2 B A m hk).symm.trans ((h1 m).trans (by rw [low1 B A m hk])))
    have hD : ∀ m, D m = vzero := vanish (c0 B) D hb (fun m hk => by
      exact (low1 B D m hk).symm.trans ((h3 m).trans (by rw [low2 B D m hk])))
    have hBC : ∀ m, 1 ≤ m → gmul B C m = vzero := by
      intro m hm
      have e := h5 m
      rw [zl A D hA m, gone0 m hm, g1] at e
      have e2 : smul q (gmul B C m) = vzero := neg_eq_zero.mp e
      rcases tf _ _ e2 with e3 | e3
      · exact absurd e3 hqz
      · exact e3
    obtain ⟨dB, hdB, hdB'⟩ := topdeg vzero B fB (nz B hb)
    obtain ⟨dC, hdC, hdC'⟩ := topdeg vzero C fC (nz C hc)
    have ht := top B C dB dC hdB hdB' hdC hdC'
    have hz : dB + dC = 0 := by
      by_contra hne
      exact ht (hBC _ (by omega))
    refine ⟨fun m hm => ⟨hA m, hdB' m (by omega), hdC' m (by omega), hD m⟩, Or.inr ⟨hA, hD, ?_⟩⟩
    have e : -(q * (c0 B * c0 C)) = 1 := by rw [ha] at hdet0; linear_combination hdet0
    exact e
  · -- case 1: B = C = 0
    have hb : c0 B = 0 := (prod A B h1).resolve_left ha
    have hc : c0 C = 0 := (prod A C h2).resolve_left ha
    have hAD : c0 A * c0 D = 1 := by rw [hb] at hdet0; linear_combination hdet0
    have hd : c0 D ≠ 0 := by
      intro hd; rw [hd] at hAD; apply h10'; linear_combination -hAD
    have hB : ∀ m, B m = vzero := vanish (c0 A) B ha (fun m hk => by
      exact (low1 A B m hk).symm.trans ((h1 m).trans (by rw [low2 A B m hk])))
    have hC : ∀ m, C m = vzero := vanish (c0 A) C ha (fun m hk => by
      exact (low1 A C m hk).symm.trans ((h2 m).trans (by rw [low2 A C m hk])))
    have hADm : ∀ m, 1 ≤ m → gmul A D m = vzero := by
      intro m hm
      have e := h5 m
      rw [zl B C hB m, smz, gone0 m hm] at e
      have e2 : gmul A D m + -0 = 0 := e
      have e3 : gmul A D m = 0 := by simpa using e2
      exact e3
    obtain ⟨dA, hdA, hdA'⟩ := topdeg vzero A fA (nz A ha)
    obtain ⟨dD, hdD, hdD'⟩ := topdeg vzero D fD (nz D hd)
    have ht := top A D dA dD hdA hdA' hdD hdD'
    have hz : dA + dD = 0 := by
      by_contra hne
      exact ht (hADm _ (by omega))
    exact ⟨fun m hm => ⟨hdA' m (by omega), hB m, hC m, hdD' m (by omega)⟩, Or.inl ⟨hB, hC, hAD⟩⟩

end OMA.X196w1

open OMA.X196w1 in
theorem OMA.solution : type_of% @OMA.S_mo_50867.main := by
  refine ⟨?_, part2, part3, ?_⟩
  · intro R V radd rmul rneg rzero rone q vzero vadd vneg smul gmul gone c0 hR _ _ hq hG
      A B C D fA fB fC fD h1 h2 h3 h4 h5
    exact part1 radd rmul rneg rzero rone q vzero vadd vneg smul gmul gone c0 hR hq hG
      A B C D fA fB fC fD h1 h2 h3 h4 h5
  · refine ⟨fun radd rmul rneg rzero rone q qInv h hq => ⟨p4a radd rmul rneg rzero rone q qInv h hq,
      p4b radd rmul rneg rzero rone q qInv h hq, p4c radd rmul rneg rzero rone q h,
      p4d radd rmul rneg rzero rone q qInv h hq⟩, pw⟩
