import OMAStatements.S_mo_372985
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_372985 Matrix

namespace OMA.X211g

theorem pairZ_eq : ∀ {d : Nat} (u v : Fin d → Int), pairZ u v = ∑ i, u i * v i
  | 0, u, v => by simp [pairZ]
  | d + 1, u, v => by rw [pairZ, pairZ_eq, Fin.sum_univ_succ]

theorem sumQ_eq : ∀ {m : Nat} (f : Fin m → ℚ), sumQ f = ∑ i, f i
  | 0, f => by simp [sumQ]
  | m + 1, f => by rw [sumQ, sumQ_eq, Fin.sum_univ_succ]

theorem matVec_eq {m : Nat} (A : Fin m → Fin m → ℚ) (v : Fin m → ℚ) :
    matVec A v = (Matrix.of A) *ᵥ v := by
  funext p
  simp [matVec, sumQ_eq, Matrix.mulVec, dotProduct]

theorem matMul_eq {m : Nat} (A B : Fin m → Fin m → ℚ) (p q : Fin m) :
    matMul A B p q = (Matrix.of A * Matrix.of B) p q := by
  simp [matMul, sumQ_eq, Matrix.mul_apply]

theorem pairZ_sub_smul {d : Nat} (u a v : Fin d → Int) (c : Int) :
    pairZ (fun k => u k - c * a k) v = pairZ u v - c * pairZ a v := by
  simp only [pairZ_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pairZ_add {d : Nat} (u a v : Fin d → Int) :
    pairZ (fun k => u k + a k) v = pairZ u v + pairZ a v := by
  simp only [pairZ_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pairZ_zero {d : Nat} (v : Fin d → Int) : pairZ (fun _ => 0) v = 0 := by
  simp [pairZ_eq]

end OMA.X211g

open OMA.X211g

theorem OMA.x211g_part1 (d r : Nat) (R : RootDatum d r) :
      (∀ (i : Fin r) (lam : Fin d → Int), simpleRefl R i (simpleRefl R i lam) = lam) ∧
      (∀ (I : Fin r → Bool) (lam : Fin d → Int), IsGDominant R lam → IsLeviDominant R I lam) ∧
      (∀ lam : Fin d → Int, IsLeviDominant R (fun _ => false) lam) := by
  refine ⟨fun i lam => ?_, fun I lam h i _ => h i rfl, fun lam i hi => absurd hi (by simp)⟩
  have h1 : simpleRefl R i lam = fun k => lam k - pairZ lam (R.coroot i) * R.alpha i k := rfl
  funext k
  rw [simpleRefl, h1, pairZ_sub_smul, R.diag_two]
  ring

theorem OMA.x211g_dom {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool} (V : FinLeviMod R I m)
    (lam : Fin d → Int) (v : Fin m → ℚ) (hv : IsHighestWeightVec V lam v) :
    IsLeviDominant R I lam := by
  intro i hi
  set E : Matrix (Fin m) (Fin m) ℚ := Matrix.of (V.E i) with hE
  set F : Matrix (Fin m) (Fin m) ℚ := Matrix.of (V.F i) with hF
  set h : Int := pairZ lam (R.coroot i) with hh
  set Hd : Matrix (Fin m) (Fin m) ℚ :=
    Matrix.diagonal (fun p => (pairZ (V.wt p) (R.coroot i) : ℚ)) with hHd
  have comm : E * F = F * E + Hd := by
    ext p q
    have := V.comm_EF i hi p q
    rw [matMul_eq, matMul_eq] at this
    rw [Matrix.add_apply, hHd, Matrix.diagonal_apply]
    linarith
  -- weight vectors
  let IsW : (Fin d → Int) → (Fin m → ℚ) → Prop := fun μ w => ∀ p, w p ≠ 0 → V.wt p = μ
  have Fw : ∀ μ w, IsW μ w → IsW (fun k => μ k - (1 : Int) * R.alpha i k) (F *ᵥ w) := by
    intro μ w hw p hp
    rw [Matrix.mulVec, dotProduct] at hp
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have hFq : V.F i p q ≠ 0 := fun h0 => hq (by rw [hF, Matrix.of_apply, h0, zero_mul])
    have hwq : w q ≠ 0 := fun h0 => hq (by rw [h0, mul_zero])
    have h1 := V.F_shift i hi p q hFq
    have h2 := hw q hwq
    funext k
    have := h1 k
    rw [h2] at this
    linarith
  have Hw : ∀ μ w, IsW μ w → Hd *ᵥ w = ((pairZ μ (R.coroot i) : Int) : ℚ) • w := by
    intro μ w hw
    funext p
    rw [hHd, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hp : w p = 0
    · rw [hp]; ring
    · rw [hw p hp]
  let vs : ℕ → Fin m → ℚ := fun k => (F ^ k) *ᵥ v
  have vs_succ : ∀ k, vs (k + 1) = F *ᵥ vs k := by
    intro k
    simp only [vs, pow_succ', Matrix.mulVec_mulVec]
  have vs_w : ∀ k : ℕ, IsW (fun j => lam j - (k : Int) * R.alpha i j) (vs k) := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have := hv.2.1 p (by simpa [vs] using hp)
      rw [this]; funext j; simp
    | succ k ih =>
      rw [vs_succ]
      have := Fw _ _ ih
      intro p hp
      rw [this p hp]
      funext j
      push_cast
      ring
  have vs_pair : ∀ k : ℕ, pairZ (fun j => lam j - (k : Int) * R.alpha i j) (R.coroot i) = h - 2 * k := by
    intro k
    rw [pairZ_sub_smul, R.diag_two]
    ring
  have Ev : E *ᵥ v = 0 := by
    funext p
    have := hv.2.2 i hi p
    rw [matVec_eq] at this
    simpa using this
  have Erel : ∀ k : ℕ, E *ᵥ vs (k + 1) = (((k : ℚ) + 1) * ((h : ℚ) - k)) • vs k := by
    intro k
    induction k with
    | zero =>
      rw [vs_succ, Matrix.mulVec_mulVec, comm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      have : vs 0 = v := by simp [vs]
      rw [this, Ev, Matrix.mulVec_zero, zero_add, Hw lam v hv.2.1, hh]
      simp
    | succ k ih =>
      rw [vs_succ (k + 1), Matrix.mulVec_mulVec, comm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        ih, Matrix.mulVec_smul, ← vs_succ, Hw _ _ (vs_w (k + 1)), vs_pair, ← add_smul]
      congr 1
      push_cast
      ring
  -- pigeonhole
  have hex : ∃ N, vs N = 0 := by
    by_contra hcon
    push Not at hcon
    have : ∀ N : Fin (m + 1), ∃ p, vs N.val p ≠ 0 := by
      intro N
      by_contra h0
      push Not at h0
      exact hcon N.val (funext h0)
    choose g hg using this
    obtain ⟨a, b, hab, hgab⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    have wa := vs_w a.val (g a) (hg a)
    have wb := vs_w b.val (g b) (hg b)
    rw [hgab] at wa
    have := congrArg (fun μ => pairZ μ (R.coroot i)) (wa.symm.trans wb)
    simp only [vs_pair] at this
    apply hab
    ext
    omega
  classical
  let N := Nat.find hex
  have hN : vs N = 0 := Nat.find_spec hex
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0] at hN
    obtain ⟨p, hp⟩ := hv.1
    apply hp
    have : vs 0 = v := by simp [vs]
    rw [← this, hN]
    rfl
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hMne : vs M ≠ 0 := Nat.find_min hex (by omega)
  have key := Erel M
  rw [← Nat.succ_eq_add_one, ← hM, hN, Matrix.mulVec_zero] at key
  have hc : ((M : ℚ) + 1) * ((h : ℚ) - M) = 0 := by
    by_contra hc
    exact hMne (by
      have := key.symm
      rwa [smul_eq_zero, or_iff_right hc] at this)
  have hM1 : (M : ℚ) + 1 ≠ 0 := by positivity
  have : (h : ℚ) = M := by
    have := (mul_eq_zero.mp hc).resolve_left hM1
    linarith
  have : h = M := by exact_mod_cast this
  show 0 ≤ h
  omega

theorem OMA.x211g_exists {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) (hm : 0 < m)
    (hrho : ∃ rho : Fin d → Int, ∀ i, I i = true → 0 < pairZ (R.alpha i) rho) :
    ∃ lam v, IsHighestWeightVec V lam v ∧ IsLeviDominant R I lam := by
  obtain ⟨rho, hrho⟩ := hrho
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun q => pairZ (V.wt q) rho) hne
  have hv : IsHighestWeightVec V (V.wt p) (fun q => if q = p then 1 else 0) := by
    refine ⟨⟨p, by simp⟩, fun q hq => ?_, fun i hi q => ?_⟩
    · by_cases h : q = p
      · rw [h]
      · simp [h] at hq
    · rw [matVec_eq]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_contra hE
      have hs := V.E_shift i hi q p hE
      have : pairZ (V.wt q) rho = pairZ (V.wt p) rho + pairZ (R.alpha i) rho := by
        rw [← pairZ_add]
        congr 1
        funext k
        exact hs k
      have := hp q (Finset.mem_univ _)
      have := hrho i hi
      omega
  exact ⟨_, _, hv, OMA.x211g_dom V _ _ hv⟩

theorem OMA.x211g_reducible {d r : Nat} (R : RootDatum d r) (I : Fin r → Bool) (m : Nat)
    (hm : 2 ≤ m) : ∃ W : FinLeviMod R I m, ¬IsIrreducible W := by
  have hmv : ∀ (u : Fin m → ℚ), matVec (fun _ _ => 0) u = fun _ => 0 := by
    intro u
    rw [matVec_eq]
    funext p
    simp [Matrix.mulVec, dotProduct]
  let W : FinLeviMod R I m :=
    { wt := fun _ _ => 0
      E := fun _ _ _ => 0
      F := fun _ _ _ => 0
      E_shift := fun _ _ _ _ h => absurd rfl h
      F_shift := fun _ _ _ _ h => absurd rfl h
      comm_EF := by
        intro i _ p q
        rw [matMul_eq, pairZ_zero]
        simp only [Matrix.mul_apply, Matrix.of_apply, mul_zero, Finset.sum_const_zero]
        simp }
  refine ⟨W, fun ⟨_, hirr⟩ => ?_⟩
  let U : LeviSubmodule W :=
    { mem := fun u => ∀ p : Fin m, p.val ≠ 0 → u p = 0
      zero_mem := fun _ _ => rfl
      add_mem := fun u v hu hv p hp => by simp [hu p hp, hv p hp]
      smul_mem := fun c u hu p hp => by simp [hu p hp]
      E_mem := fun i _ u _ => by
        show ∀ p : Fin m, p.val ≠ 0 → matVec (fun _ _ => 0) u p = 0
        intro p _
        rw [hmv]
      F_mem := fun i _ u _ => by
        show ∀ p : Fin m, p.val ≠ 0 → matVec (fun _ _ => 0) u p = 0
        intro p _
        rw [hmv] }
  rcases hirr U with h | h
  · have := h (fun p => if p.val = 0 then 1 else 0) (fun p hp => by simp [hp]) ⟨0, by omega⟩
    simp at this
  · have := h (fun p => if p.val = 1 then 1 else 0) ⟨1, by omega⟩ (by simp)
    simp at this

namespace OMA.X211g

theorem sum_val_eq {n : ℕ} (t : ℕ) (f : Fin (n + 1) → ℚ) :
    ∑ k : Fin (n + 1), (if k.val = t then f k else 0) = if h : t < n + 1 then f ⟨t, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (Fin.ext e)
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    omega

theorem sum_val_eq2 {n : ℕ} (t : ℕ) (f : Fin (n + 1) → ℚ) :
    ∑ k : Fin (n + 1), (if t = k.val + 1 then f k else 0) =
      if h : 0 < t ∧ t - 1 < n + 1 then f ⟨t - 1, h.2⟩ else 0 := by
  have : ∀ k : Fin (n + 1), (if t = k.val + 1 then f k else 0) =
      (if k.val = t - 1 ∧ 0 < t then f k else 0) := by
    intro k
    congr 1
    apply propext
    omega
  simp only [this]
  by_cases ht : 0 < t
  · simp only [ht, and_true, true_and]
    rw [sum_val_eq]
  · simp [ht]

theorem pair_alpha0 (lam : Fin 3 → Int) :
    pairZ lam (gl3Alpha 0) = lam 0 - lam 1 := by
  rw [pairZ_eq, Fin.sum_univ_three]
  have h0 : gl3Alpha 0 0 = 1 := rfl
  have h1 : gl3Alpha 0 1 = -1 := rfl
  have h2 : gl3Alpha 0 2 = 0 := rfl
  rw [h0, h1, h2]
  ring

theorem I_eq : ∀ i, gl2x1Subset i = true → i = 0 := by decide

end OMA.X211g

def OMA.x211g_V (lam : Fin 3 → Int) (n : ℕ) (hn : (n : Int) = lam 0 - lam 1) :
    FinLeviMod gl3Datum gl2x1Subset (n + 1) where
  wt := fun p k => lam k - (p.val : Int) * gl3Alpha 0 k
  E := fun i p q => if i = 0 ∧ q.val = p.val + 1 then (q.val : ℚ) * ((n : ℚ) - q.val + 1) else 0
  F := fun i p q => if i = 0 ∧ p.val = q.val + 1 then 1 else 0
  E_shift := by
    intro i hi p q hE k
    have hi0 := OMA.X211g.I_eq i hi
    subst hi0
    have hq : q.val = p.val + 1 := by
      by_contra hc
      exact hE (by simp [hc])
    show lam k - (p.val : Int) * gl3Alpha 0 k = lam k - (q.val : Int) * gl3Alpha 0 k + gl3Alpha 0 k
    rw [hq]
    push_cast
    ring
  F_shift := by
    intro i hi p q hF k
    have hi0 := OMA.X211g.I_eq i hi
    subst hi0
    have hp : p.val = q.val + 1 := by
      by_contra hc
      exact hF (by simp [hc])
    show lam k - (p.val : Int) * gl3Alpha 0 k + gl3Alpha 0 k = lam k - (q.val : Int) * gl3Alpha 0 k
    rw [hp]
    push_cast
    ring
  comm_EF := by
    intro i hi p q
    have hi0 := OMA.X211g.I_eq i hi
    subst hi0
    show matMul (fun p q => if (0 : Fin 2) = 0 ∧ q.val = p.val + 1 then (q.val : ℚ) * ((n : ℚ) - q.val + 1) else 0)
        (fun p q => if (0 : Fin 2) = 0 ∧ p.val = q.val + 1 then 1 else 0) p q +
      -matMul (fun p q => if (0 : Fin 2) = 0 ∧ p.val = q.val + 1 then 1 else 0)
        (fun p q => if (0 : Fin 2) = 0 ∧ q.val = p.val + 1 then (q.val : ℚ) * ((n : ℚ) - q.val + 1) else 0) p q
      = if p = q then ((pairZ (fun k => lam k - (p.val : Int) * gl3Alpha 0 k) (gl3Alpha 0) : Int) : ℚ) else 0
    rw [pairZ_sub_smul, OMA.X211g.pair_alpha0, OMA.X211g.pair_alpha0, ← hn]
    simp only [matMul, sumQ_eq, true_and, ite_mul, one_mul, zero_mul]
    rw [OMA.X211g.sum_val_eq, OMA.X211g.sum_val_eq2]
    have h00 : gl3Alpha 0 0 = 1 := rfl
    have h01 : gl3Alpha 0 1 = -1 := rfl
    rw [h00, h01]
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true]
      rcases p with ⟨p, hp⟩
      simp only
      by_cases h1 : p + 1 < n + 1
      · by_cases h2 : 0 < p ∧ p - 1 < n + 1
        · rw [dif_pos h1, dif_pos h2]
          have : p - 1 + 1 = p := by omega
          simp only [this, if_true]
          push_cast
          ring
        · rw [dif_pos h1, dif_neg h2]
          have : p = 0 := by omega
          subst this
          simp
      · have : p = n := by omega
        subst this
        rw [dif_neg h1]
        by_cases h2 : 0 < p ∧ p - 1 < p + 1
        · rw [dif_pos h2]
          have : p - 1 + 1 = p := by omega
          simp only [this, if_true]
          push_cast
          ring
        · rw [dif_neg h2]
          have : p = 0 := by omega
          subst this
          simp
    · rw [if_neg hpq]
      rcases p with ⟨p, hp⟩
      rcases q with ⟨q, hq⟩
      have hpq' : p ≠ q := fun e => hpq (Fin.ext e)
      simp only
      split_ifs <;> first | ring1 | (exfalso; omega)

theorem OMA.x211g_mvE (lam : Fin 3 → Int) (n : ℕ) (hn : (n : Int) = lam 0 - lam 1)
    (u : Fin (n + 1) → ℚ) (p : Fin (n + 1)) :
    matVec ((OMA.x211g_V lam n hn).E 0) u p =
      if h : p.val + 1 < n + 1 then ((p.val : ℚ) + 1) * ((n : ℚ) - p.val) * u ⟨p.val + 1, h⟩
      else 0 := by
  show sumQ (fun q => (if (0 : Fin 2) = 0 ∧ q.val = p.val + 1 then
    (q.val : ℚ) * ((n : ℚ) - q.val + 1) else 0) * u q) = _
  simp only [sumQ_eq, true_and, ite_mul, zero_mul]
  rw [OMA.X211g.sum_val_eq]
  split_ifs
  · push_cast; ring
  · rfl

theorem OMA.x211g_mvF (lam : Fin 3 → Int) (n : ℕ) (hn : (n : Int) = lam 0 - lam 1)
    (u : Fin (n + 1) → ℚ) (p : Fin (n + 1)) :
    matVec ((OMA.x211g_V lam n hn).F 0) u p =
      if h : 0 < p.val then u ⟨p.val - 1, by omega⟩ else 0 := by
  show sumQ (fun q => (if (0 : Fin 2) = 0 ∧ p.val = q.val + 1 then (1 : ℚ) else 0) * u q) = _
  simp only [sumQ_eq, true_and, ite_mul, zero_mul, one_mul]
  rw [OMA.X211g.sum_val_eq2]
  by_cases h : 0 < p.val
  · rw [dif_pos ⟨h, by omega⟩, dif_pos h]
  · rw [dif_neg (fun h' => h h'.1), dif_neg h]

theorem OMA.x211g_irred (lam : Fin 3 → Int) (n : ℕ) (hn : (n : Int) = lam 0 - lam 1) :
    IsIrreducible (OMA.x211g_V lam n hn) := by
  refine ⟨by omega, fun U => ?_⟩
  by_cases hz : ∀ u, U.mem u → ∀ p, u p = 0
  · exact Or.inl hz
  right
  push Not at hz
  obtain ⟨u0, hu0, p0, hp0⟩ := hz
  have hI : gl2x1Subset 0 = true := rfl
  let e : ℕ → Fin (n + 1) → ℚ := fun k p => if p.val = k then 1 else 0
  -- step A: e 0 ∈ U
  have stepA : ∀ t (ht : t < n + 1) u, U.mem u → (∀ p : Fin (n + 1), t < p.val → u p = 0) →
      u ⟨t, ht⟩ ≠ 0 → U.mem (e 0) := by
    intro t
    induction t with
    | zero =>
      intro ht u hu hsupp hne
      have := U.smul_mem (1 / u ⟨0, ht⟩) u hu
      convert this using 1
      funext p
      by_cases hp : p.val = 0
      · have : p = ⟨0, ht⟩ := Fin.ext hp
        subst this
        simp only [e]
        rw [if_pos trivial, one_div, inv_mul_cancel₀ hne]
      · simp only [e, hp, if_false]
        rw [hsupp p (by omega), mul_zero]
    | succ t ih =>
      intro ht u hu hsupp hne
      apply ih (by omega) _ (U.E_mem 0 hI u hu)
      · intro p hp
        rw [OMA.x211g_mvE]
        split_ifs with h
        · rw [hsupp _ (by simp; omega), mul_zero]
        · rfl
      · rw [OMA.x211g_mvE, dif_pos (by simp; omega)]
        have h1 : ((t : ℚ) + 1) ≠ 0 := by positivity
        have h2 : ((n : ℚ) - t) ≠ 0 := by
          have : t < n := by omega
          have : (t : ℚ) < n := by exact_mod_cast this
          linarith
        exact mul_ne_zero (mul_ne_zero h1 h2) hne
  have he0 : U.mem (e 0) := by
    classical
    let S := (Finset.univ : Finset (Fin (n + 1))).filter (fun p => u0 p ≠ 0)
    have hS : S.Nonempty := ⟨p0, by simp [S, hp0]⟩
    let t := S.max' hS
    have htS : t ∈ S := S.max'_mem hS
    apply stepA t.val t.isLt u0 hu0
    · intro p hp
      by_contra hc
      have : p ∈ S := by simp [S, hc]
      have := S.le_max' p this
      have : p.val ≤ t.val := this
      omega
    · simpa [S] using htS
  -- step B: all e k ∈ U
  have stepB : ∀ k, k < n + 1 → U.mem (e k) := by
    intro k
    induction k with
    | zero => intro _; exact he0
    | succ k ih =>
      intro hk
      have := U.F_mem 0 hI _ (ih (by omega))
      convert this using 1
      funext p
      rw [OMA.x211g_mvF]
      by_cases hp : 0 < p.val
      · rw [dif_pos hp]
        simp only [e]
        congr 1
        apply propext
        omega
      · rw [dif_neg hp]
        simp only [e]
        rw [if_neg (by omega)]
  -- step C
  intro u
  have stepC : ∀ j, j ≤ n + 1 → U.mem (fun p => if p.val < j then u p else 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      convert U.zero_mem using 1
      funext p
      simp
    | succ j ih =>
      intro hj
      have := U.add_mem _ _ (ih (by omega)) (U.smul_mem (u ⟨j, by omega⟩) _ (stepB j (by omega)))
      convert this using 1
      funext p
      simp only [e]
      by_cases h1 : p.val < j
      · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]
        ring
      · by_cases h2 : p.val = j
        · rcases p with ⟨p, hp⟩
          simp only at h2
          subst h2
          simp
        · rw [if_neg (by omega), if_neg h1, if_neg h2]
          ring
  convert stepC (n + 1) le_rfl using 1
  funext p
  rw [if_pos p.isLt]

theorem OMA.x211g_hw (lam : Fin 3 → Int) (n : ℕ) (hn : (n : Int) = lam 0 - lam 1) :
    IsHighestWeightVec (OMA.x211g_V lam n hn) lam (fun p => if p.val = 0 then 1 else 0) := by
  refine ⟨⟨⟨0, by omega⟩, by simp⟩, fun p hp => ?_, fun i hi p => ?_⟩
  · have : p.val = 0 := by
      by_contra h
      simp [h] at hp
    funext k
    show lam k - (p.val : Int) * gl3Alpha 0 k = lam k
    rw [this]
    ring
  · have := OMA.X211g.I_eq i hi
    subst this
    rw [OMA.x211g_mvE]
    split_ifs <;> simp_all

theorem OMA.x211g_part4 :
    (∃ lam : Fin 3 → Int, IsLeviDominant gl3Datum gl2x1Subset lam ∧ ¬IsGDominant gl3Datum lam) ∧
     (∀ lam : Fin 3 → Int, IsLeviDominant gl3Datum gl2x1Subset lam →
       ∃ (m : Nat) (V : FinLeviMod gl3Datum gl2x1Subset m),
         (m : Int) = lam 0 - lam 1 + 1 ∧
         IsIrreducible V ∧
         ∃ v, IsHighestWeightVec V lam v) ∧
     (∃ W : FinLeviMod gl3Datum gl2x1Subset 3, ¬IsIrreducible W) := by
  refine ⟨⟨![1, 1, 2], ?_, ?_⟩, fun lam hlam => ?_, OMA.x211g_reducible _ _ 3 (by norm_num)⟩
  · intro i hi
    have := OMA.X211g.I_eq i hi
    subst this
    show 0 ≤ pairZ ![1, 1, 2] (gl3Alpha 0)
    rw [OMA.X211g.pair_alpha0]
    simp
  · intro h
    have := h 1 rfl
    have e : pairZ ![(1 : Int), 1, 2] (gl3Datum.coroot 1) = -1 := by decide
    omega
  · have h0 := hlam 0 rfl
    have : pairZ lam (gl3Datum.coroot 0) = lam 0 - lam 1 := OMA.X211g.pair_alpha0 lam
    rw [this] at h0
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : Int) = lam 0 - lam 1 := ⟨(lam 0 - lam 1).toNat, by omega⟩
    refine ⟨n + 1, OMA.x211g_V lam n hn, by push_cast; omega, OMA.x211g_irred lam n hn, _,
      OMA.x211g_hw lam n hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_372985.main := by
  refine ⟨OMA.x211g_part1, fun d r m R I V => ⟨fun lam v hv => OMA.x211g_dom V lam v hv,
    fun hm hrho => OMA.x211g_exists V hm hrho⟩, ?_, OMA.x211g_part4⟩
  intro d r m1 m2 R I _ _ h1 h2
  exact OMA.x211g_reducible R I (m1 + m2) (by omega)
