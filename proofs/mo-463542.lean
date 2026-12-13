import OMAStatements.S_mo_463542
import Mathlib
-- Credit: @pankajarm

namespace OMA.X463542

open OMA.S_mo_463542

theorem hodgeSum_eq {M : Type} [AddCommMonoid M] :
    ∀ (m : ℕ) (f : Fin m → M), hodgeSum m f = ∑ i, f i
  | 0, _ => by simp [hodgeSum]
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc, ← hodgeSum_eq m]
    rfl

theorem kill {k V : Type} [Field k] [AddCommGroup V] [Module k V] (n : ℕ)
    (π : Fin (n + 1) → (V × V) → (V × V)) (B : V × V → V × V → k × k)
    (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B) (x : V × V)
    (p0 q0 : Fin (n + 1)) (hpq : p0.val + q0.val = n)
    (h : ∀ w, B x (π q0 w) = 0) : π p0 x = 0 := by
  obtain ⟨hB1, hB2, -, -, hOrth, hNd⟩ := hP
  obtain ⟨-, -, hSum, -⟩ := hD
  apply hNd
  intro w
  let L : (V × V) →+ k × k := AddMonoidHom.mk' (fun z => B (π p0 x) z) (hB2 _)
  let R : (V × V) →+ k × k := AddMonoidHom.mk' (fun z => B z (π q0 w)) (fun a b => hB1 a b _)
  have e1 : B (π p0 x) w = ∑ q, B (π p0 x) (π q w) := by
    conv_lhs => rw [← hSum w, hodgeSum_eq]
    exact map_sum L _ _
  have e2 : B x (π q0 w) = ∑ p, B (π p x) (π q0 w) := by
    conv_lhs => rw [← hSum x, hodgeSum_eq]
    exact map_sum R _ _
  rw [e1, Finset.sum_eq_single q0]
  · rw [← h w, e2, Finset.sum_eq_single p0]
    · intro p _ hp
      apply hOrth
      intro hc
      exact hp (Fin.ext (by omega))
    · simp
  · intro q _ hq
    apply hOrth
    intro hc
    exact hq (Fin.ext (by omega))
  · simp

theorem conj_kill {k V : Type} [Field k] [AddCommGroup V] [Module k V] (n : ℕ)
    (π : Fin (n + 1) → (V × V) → (V × V)) (hD : IsHodgeDecomp k n π) (v : V)
    (p : Fin (n + 1)) (h : π p (v, 0) = 0) : π (Fin.rev p) (v, 0) = 0 := by
  have := hD.2.2.2 p (v, 0)
  rw [h] at this
  have c0 : cConj ((v, 0) : V × V) = (v, 0) := by simp [cConj]
  have c1 : cConj (0 : V × V) = 0 := by simp [cConj]
  rw [c0, c1] at this
  exact this.symm

theorem coniv2 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (n : ℕ) (hn : 1 ≤ n)
    (π : Fin (n + 1) → (V × V) → (V × V)) (B : V × V → V × V → k × k)
    (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B) (v : V)
    (h1 : ∀ w, B (v, 0) (π (Fin.last n) w) = 0)
    (h2 : ∀ w, B (v, 0) (π ⟨n - 1, by omega⟩ w) = 0) : HasConiveau π 2 v := by
  have z0 : π 0 (v, 0) = 0 := kill n π B hD hP _ 0 (Fin.last n) (by simp) h1
  have z1 : π ⟨1, by omega⟩ (v, 0) = 0 :=
    kill n π B hD hP _ ⟨1, by omega⟩ ⟨n - 1, by omega⟩ (by simp; omega) h2
  have z2 := conj_kill n π hD v _ z0
  have z3 := conj_kill n π hD v _ z1
  intro p hp
  rcases hp with hp | hp
  · interval_cases h : p.val
    · rw [show p = 0 from Fin.ext h]; exact z0
    · rw [show p = ⟨1, by omega⟩ from Fin.ext h]; exact z1
  · by_cases hp0 : n - p.val = 0
    · rw [show p = Fin.rev 0 from Fin.ext (by simp; omega)]; exact z2
    · rw [show p = Fin.rev ⟨1, by omega⟩ from Fin.ext (by simp; omega)]; exact z3

theorem part1 (k V : Type) [Field k] [AddCommGroup V] [Module k V] (n : ℕ) (hn : 1 ≤ n)
    (π : Fin (n + 1) → (V × V) → (V × V)) (B : V × V → V × V → k × k)
    (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B) (v : V)
    (h1 : ∀ w, B (v, 0) (π (Fin.last n) w) = 0)
    (h2 : ∀ w, B (v, 0) (π ⟨n - 1, by omega⟩ w) = 0) :
    HasConiveau π 2 v ∧ (HasConiveau π 2 v ↔ HasConiveau π 1 v) := by
  have H := coniv2 n hn π B hD hP v h1 h2
  refine ⟨H, ⟨fun h p hp => h p (by omega), fun _ => H⟩⟩

theorem part2 (k V : Type) [Field k] [AddCommGroup V] [Module k V] (n : ℕ) (hn : n ≤ 3)
    (π : Fin (n + 1) → (V × V) → (V × V)) (hD : IsHodgeDecomp k n π) (v : V)
    (h : HasConiveau π 2 v) : v = 0 := by
  have hs := hD.2.2.1 (v, 0)
  rw [hodgeSum_eq] at hs
  have : ∀ p : Fin (n + 1), π p (v, 0) = 0 := fun p => h p (by omega)
  simp only [this, Finset.sum_const_zero] at hs
  exact (congrArg Prod.fst hs).symm

theorem part3 (k V : Type) [Field k] [AddCommGroup V] [Module k V] (n : ℕ) (hn : 1 ≤ n)
    (π : Fin (n + 1) → (V × V) → (V × V)) (B : V × V → V × V → k × k)
    (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B)
    (v : V) (ω₀ : V × V) (ω₁ : V × V → V × V)
    (h1 : ∀ w, B (v, 0) (π (Fin.last n) w) = 0)
    (hs : ∀ w, ∃ ξ, ω₁ ξ = π ⟨n - 1, by omega⟩ w)
    (ht : ∀ ξ (t : k), B (v, 0) (ω₀ + t • ω₁ ξ) = 0) :
    B (v, 0) ω₀ = 0 ∧ (∀ ξ, B (v, 0) (ω₁ ξ) = 0) ∧ HasConiveau π 2 v := by
  have a0 : B (v, 0) ω₀ = 0 := by
    have := ht ω₀ 0
    rwa [zero_smul, add_zero] at this
  have a1 : ∀ ξ, B (v, 0) (ω₁ ξ) = 0 := by
    intro ξ
    have := ht ξ 1
    rwa [one_smul, hP.2.1, a0, zero_add] at this
  refine ⟨a0, a1, coniv2 n hn π B hD hP v h1 ?_⟩
  intro w
  obtain ⟨ξ, hξ⟩ := hs w
  rw [← hξ]
  exact a1 ξ

theorem P0 {k : Type} [Field k] (z : (Fin 3 → k) × (Fin 3 → k)) :
    k3Proj 0 z = (![(2:k)⁻¹ * (z.1 0 - z.2 1), (2:k)⁻¹ * (z.1 1 + z.2 0), 0],
      ![(2:k)⁻¹ * (z.2 0 + z.1 1), (2:k)⁻¹ * (z.2 1 - z.1 0), 0]) := by
  ext j <;> fin_cases j <;> rfl

theorem P1 {k : Type} [Field k] (z : (Fin 3 → k) × (Fin 3 → k)) :
    k3Proj 1 z = (![0, 0, z.1 2], ![0, 0, z.2 2]) := by
  ext j <;> fin_cases j <;> rfl

theorem P2 {k : Type} [Field k] (z : (Fin 3 → k) × (Fin 3 → k)) :
    k3Proj 2 z = (![(2:k)⁻¹ * (z.1 0 + z.2 1), (2:k)⁻¹ * (z.1 1 - z.2 0), 0],
      ![(2:k)⁻¹ * (z.2 0 - z.1 1), (2:k)⁻¹ * (z.2 1 + z.1 0), 0]) := by
  ext j <;> fin_cases j <;> rfl

theorem PP {k : Type} [Field k] (p : Fin 3) (z : (Fin 3 → k) × (Fin 3 → k)) :
    k3Proj p z = if p = 0 then (![(2:k)⁻¹ * (z.1 0 - z.2 1), (2:k)⁻¹ * (z.1 1 + z.2 0), 0],
      ![(2:k)⁻¹ * (z.2 0 + z.1 1), (2:k)⁻¹ * (z.2 1 - z.1 0), 0]) else if p = 1 then
      (![0, 0, z.1 2], ![0, 0, z.2 2]) else
      (![(2:k)⁻¹ * (z.1 0 + z.2 1), (2:k)⁻¹ * (z.1 1 - z.2 0), 0],
      ![(2:k)⁻¹ * (z.2 0 - z.1 1), (2:k)⁻¹ * (z.2 1 + z.1 0), 0]) := by
  fin_cases p
  · exact P0 z
  · exact P1 z
  · exact P2 z

theorem part4 (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
      IsHodgeDecomp k 2 (@k3Proj k _) ∧
      IsHodgePairing k 2 (@k3Proj k _) (@k3Pair k _) ∧
      ∃ h : Fin 3 → k,
        h ≠ 0 ∧ HasConiveau (@k3Proj k _) 1 h ∧ ¬ HasConiveau (@k3Proj k _) 2 h := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · intro z w
      rw [PP, PP, PP]
      split_ifs <;> ext j <;> fin_cases j <;> simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mulI, cConj, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_zero_zero, Prod.neg_mk, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.reduceRev, ite_true, ite_false, if_true, if_false, Fin.reduceEq, mul_zero, zero_add, add_zero, neg_zero] <;> ring
    · intro c z
      rw [PP, PP]
      split_ifs <;> ext j <;> fin_cases j <;> simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mulI, cConj, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_zero_zero, Prod.neg_mk, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.reduceRev, ite_true, ite_false, if_true, if_false, Fin.reduceEq, mul_zero, zero_add, add_zero, neg_zero] <;> ring
    · intro z
      rw [PP, PP]
      split_ifs <;> ext j <;> fin_cases j <;> simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mulI, cConj, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_zero_zero, Prod.neg_mk, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.reduceRev, ite_true, ite_false, if_true, if_false, Fin.reduceEq, mul_zero, zero_add, add_zero, neg_zero] <;> ring
  · intro p q z
    fin_cases p <;> fin_cases q <;> simp only [P0, P1, P2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mulI, cConj, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_zero_zero, Prod.neg_mk, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.reduceRev, ite_true, ite_false, if_true, if_false, Fin.reduceEq, mul_zero, zero_add, add_zero, neg_zero] <;> ext j <;> fin_cases j <;> simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mulI, cConj, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_zero_zero, Prod.neg_mk, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.reduceRev, ite_true, ite_false, if_true, if_false, Fin.reduceEq, mul_zero, zero_add, add_zero, neg_zero] <;> field_simp <;> ring
  · intro z
    show 0 + k3Proj 0 z + k3Proj 1 z + k3Proj 2 z = z
    rw [P0, P1, P2]
    ext j <;> fin_cases j <;> simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mulI, cConj, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_zero_zero, Prod.neg_mk, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.reduceRev, ite_true, ite_false, if_true, if_false, Fin.reduceEq, mul_zero, zero_add, add_zero, neg_zero] <;> field_simp <;> ring
  · intro p z
    fin_cases p <;> simp only [P0, P1, P2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mulI, cConj, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_zero_zero, Prod.neg_mk, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.reduceRev, ite_true, ite_false, if_true, if_false, Fin.reduceEq, mul_zero, zero_add, add_zero, neg_zero] <;> simp only [P0, P1, P2] <;> ext j <;> fin_cases j <;> simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mulI, cConj, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_zero_zero, Prod.neg_mk, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.reduceRev, ite_true, ite_false, if_true, if_false, Fin.reduceEq, mul_zero, zero_add, add_zero, neg_zero] <;> ring
  · intro z₁ z₂ w
    simp only [k3Pair]; ext <;> simp <;> ring
  · intro z w₁ w₂
    simp only [k3Pair]; ext <;> simp <;> ring
  · intro c z w
    simp only [k3Pair]; constructor <;> ext <;> simp <;> ring
  · intro z w
    simp only [k3Pair, mulI]; constructor <;> ext <;> simp <;> ring
  · intro p q z w hpq
    fin_cases p <;> fin_cases q <;> simp at hpq <;> simp only [PP] <;> simp [k3Pair] <;> constructor <;> ring
  · intro z hz
    have h0 := hz (Pi.single 0 1, 0)
    have h1 := hz (Pi.single 1 1, 0)
    have h2 := hz (Pi.single 2 1, 0)
    simp [k3Pair] at h0 h1 h2
    ext j <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨Pi.single 2 1, ?_, ?_, ?_⟩
    · intro h; have := congrFun h 2; simp at this
    · intro p hp
      simp at hp
      rcases hp with hp | hp
      · rw [hp, P0]; ext j <;> fin_cases j <;> simp
      · rw [show p = 2 from Fin.ext (by simp; omega), P2]; ext j <;> fin_cases j <;> simp
    · intro h
      have := congrArg (fun z => z.1 2) (h 1 (by simp))
      simp [P1] at this

theorem solution' : type_of% @OMA.S_mo_463542.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.X463542

theorem OMA.solution : type_of% @OMA.S_mo_463542.main := OMA.X463542.solution'
