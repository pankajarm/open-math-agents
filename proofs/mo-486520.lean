import OMAStatements.S_mo_486520
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

open OMA.S_mo_486520

private lemma act_zero {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) :
    S.act 0 = 0 := by
  have h := S.map_add 0 0
  rw [add_zero] at h
  simpa using h.symm

private lemma act_sub {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (x y : M) :
    S.act (x - y) = S.act x - S.act y := by
  have h := S.map_add (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma iterAct_zero {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (x : M) :
    iterAct S 0 x = x := rfl

private lemma iterAct_succ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ) (x : M) :
    iterAct S (k + 1) x = S.act (iterAct S k x) := by
  simp only [iterAct, Function.iterate_succ_apply']

private lemma iterAct_add {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (a b : ℕ) (x : M) :
    iterAct S (a + b) x = iterAct S a (iterAct S b x) := by
  simp only [iterAct, Function.iterate_add_apply]

private lemma iterAct_map_add {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M)
    (k : ℕ) (x y : M) :
    iterAct S k (x + y) = iterAct S k x + iterAct S k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterAct_succ, iterAct_succ, iterAct_succ, ih, S.map_add]

private lemma iterAct_map_zero {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ) :
    iterAct S k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterAct_succ, ih, act_zero]

private lemma iterAct_fixed {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M)
    {x : M} (hx : S.act x = x) (k : ℕ) :
    iterAct S k x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterAct_succ, ih, hx]

private lemma normSum_add {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M)
    (a b : ℕ) (x : M) :
    normSum S (a + b) x = normSum S a x + iterAct S a (normSum S b x) := by
  induction b with
  | zero => simp [normSum, iterAct_map_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, normSum, ih, normSum, iterAct_map_add, add_assoc, ← iterAct_add]

private lemma normSum_map_add {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M)
    (k : ℕ) (x y : M) :
    normSum S k (x + y) = normSum S k x + normSum S k y := by
  induction k with
  | zero => simp [normSum]
  | succ k ih =>
    rw [normSum, normSum, normSum, ih, iterAct_map_add]
    abel

private lemma normSum_telescope {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M)
    (k : ℕ) (x : M) :
    normSum S k (S.act x - x) = iterAct S k x - x := by
  induction k with
  | zero => simp [normSum, iterAct]
  | succ k ih =>
    rw [normSum, ih, iterAct_succ]
    have hsub : iterAct S k (S.act x - x) = S.act (iterAct S k x) - iterAct S k x := by
      clear ih
      induction k with
      | zero => rfl
      | succ k ih2 =>
        rw [iterAct_succ, ih2, act_sub, iterAct_succ]
    rw [hsub]
    abel

private lemma normSum_one {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (x : M) :
    normSum S 1 x = x := by
  simp [normSum, iterAct]

private lemma kaletha_isCocycle2 {d : ℕ} {A : Type} [AddCommGroup A]
    (SA : CyclicMod d A) (π : A) (hπ : SA.act π = π) :
    IsCocycle2 SA (kalethaCocycle π) := by
  intro a b c
  have hinv : ∀ k, iterAct SA k (kalethaCocycle π b c) = kalethaCocycle π b c := by
    intro k
    unfold kalethaCocycle
    split
    · exact iterAct_map_zero SA k
    · exact iterAct_fixed SA hπ k
  rw [hinv a.1]
  simp only [kalethaCocycle]
  by_cases hbc : b.1 + c.1 < d <;> by_cases hab : a.1 + b.1 < d
  · have hmod_bc : (b.1 + c.1) % d = b.1 + c.1 := Nat.mod_eq_of_lt hbc
    have hmod_ab : (a.1 + b.1) % d = a.1 + b.1 := Nat.mod_eq_of_lt hab
    simp only [if_pos hbc, if_pos hab, hmod_bc, hmod_ab, zero_add, add_zero, Nat.add_assoc]
  · have hmod_bc : (b.1 + c.1) % d = b.1 + c.1 := Nat.mod_eq_of_lt hbc
    have hmod_ab : (a.1 + b.1) % d = a.1 + b.1 - d := by
      have : a.1 + b.1 < d + d := Nat.add_lt_add a.2 b.2
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h1 : ¬ (a.1 + (b.1 + c.1) < d) := by omega
    have h2 : a.1 + b.1 - d + c.1 < d := by omega
    simp only [if_pos hbc, if_neg hab, hmod_bc, hmod_ab, if_neg h1, if_pos h2, zero_add]
  · have hmod_bc : (b.1 + c.1) % d = b.1 + c.1 - d := by
      have : b.1 + c.1 < d + d := Nat.add_lt_add b.2 c.2
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmod_ab : (a.1 + b.1) % d = a.1 + b.1 := Nat.mod_eq_of_lt hab
    have h1 : a.1 + (b.1 + c.1 - d) < d := by omega
    have h2 : ¬ (a.1 + b.1 + c.1 < d) := by omega
    simp only [if_neg hbc, if_pos hab, hmod_bc, hmod_ab, if_pos h1, if_neg h2, add_zero]
  · have hmod_bc : (b.1 + c.1) % d = b.1 + c.1 - d := by
      have : b.1 + c.1 < d + d := Nat.add_lt_add b.2 c.2
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmod_ab : (a.1 + b.1) % d = a.1 + b.1 - d := by
      have : a.1 + b.1 < d + d := Nat.add_lt_add a.2 b.2
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [if_neg hbc, if_neg hab, hmod_bc, hmod_ab]
    by_cases hsum : a.1 + b.1 + c.1 < 2 * d
    · rw [if_pos (by omega), if_pos (by omega), add_zero, zero_add]
    · rw [if_neg (by omega), if_neg (by omega)]

private lemma kaletha_isCoboundary2_iff {d : ℕ} (hd : 0 < d) {A : Type} [AddCommGroup A]
    (SA : CyclicMod d A) (π : A) :
    IsCoboundary2 SA (kalethaCocycle π) ↔ ∃ u : A, normSum SA d u = π := by
  constructor
  · rintro ⟨f, hf⟩
    by_cases hd1 : d = 1
    · subst hd1
      exact ⟨π, normSum_one SA π⟩
    · have hd2 : 1 < d := by omega
      have hf0 : f ⟨0, hd⟩ = 0 := by
        have h00 := hf ⟨0, hd⟩ ⟨0, hd⟩
        simp [kalethaCocycle, iterAct, hd] at h00
        exact h00.symm
      let u := f ⟨1, hd2⟩
      have hfk : ∀ k (hk : k < d), f ⟨k, hk⟩ = normSum SA k u := by
        intro k
        induction k with
        | zero => intro hk; simpa [normSum] using hf0
        | succ k ih =>
          intro hk
          have hk' : k < d := by omega
          have hstep := hf ⟨k, hk'⟩ ⟨1, hd2⟩
          simp only [kalethaCocycle] at hstep
          rw [if_pos hk] at hstep
          have hmod : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt hk
          have hfin : (⟨(k + 1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk')⟩ : Fin d) = ⟨k + 1, hk⟩ :=
            Fin.ext hmod
          rw [hfin] at hstep
          rw [normSum, ← ih hk']
          have hstep' : iterAct SA k u - f ⟨k + 1, hk⟩ + f ⟨k, hk'⟩ = 0 := hstep.symm
          exact (eq_of_sub_eq_zero (by rw [← hstep']; abel)).symm
      refine ⟨u, ?_⟩
      have hlast := hf ⟨d - 1, by omega⟩ ⟨1, hd2⟩
      simp only [kalethaCocycle] at hlast
      have hge : ¬ (d - 1 + 1 < d) := by omega
      rw [if_neg hge] at hlast
      have hmod0 : (d - 1 + 1) % d = 0 := by
        have : d - 1 + 1 = d := by omega
        rw [this, Nat.mod_self]
      have hfin0 : (⟨(d - 1 + 1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le (d - 1)) (by omega))⟩ : Fin d) = ⟨0, hd⟩ :=
        Fin.ext hmod0
      rw [hfin0, hf0, hfk (d - 1) (by omega), sub_zero] at hlast
      have hdeq : d = (d - 1) + 1 := by omega
      have hns : normSum SA d u = normSum SA (d - 1 + 1) u := congrArg (fun k => normSum SA k u) hdeq
      rw [hns, normSum, add_comm]
      exact hlast.symm
  · rintro ⟨u, hu⟩
    refine ⟨fun a => normSum SA a.1 u, fun a b => ?_⟩
    dsimp only
    unfold kalethaCocycle
    by_cases hab : a.1 + b.1 < d
    · rw [if_pos hab, Nat.mod_eq_of_lt hab, normSum_add]
      abel
    · rw [if_neg hab]
      have hmod : (a.1 + b.1) % d = a.1 + b.1 - d := by
        have : a.1 + b.1 < d + d := Nat.add_lt_add a.2 b.2
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsum : a.1 + b.1 = d + (a.1 + b.1) % d := by omega
      have hns : normSum SA (a.1 + b.1) u = π + normSum SA ((a.1 + b.1) % d) u := by
        conv_lhs => rw [hsum]
        rw [normSum_add, hu]
        simp only [iterAct, SA.iter_d]
      rw [normSum_add] at hns
      have hpi : π = normSum SA a.1 u + iterAct SA a.1 (normSum SA b.1 u) - normSum SA ((a.1 + b.1) % d) u := by
        rw [hns]; abel
      rw [hpi]; abel

private lemma normSum_pair {d : ℕ} {M A T : Type}
    [AddCommGroup M] [AddCommGroup A] [AddCommGroup T]
    {SM : CyclicMod d M} {SA : CyclicMod d A} {ST : CyclicMod d T}
    (P : EquivPairing SM SA ST) (π : A) (hπ : SA.act π = π) (m : M) (k : ℕ) :
    normSum ST k (P.pair m π) = P.pair (normSum SM k m) π := by
  have hiter : ∀ j, iterAct ST j (P.pair m π) = P.pair (iterAct SM j m) π := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [iterAct_succ, iterAct_succ, ih, P.equivariant, hπ]
  induction k with
  | zero =>
    simp only [normSum]
    have h0 := P.map_add_left 0 0 π
    rw [add_zero] at h0
    exact (by simpa using h0 : P.pair 0 π = 0).symm
  | succ k ih =>
    rw [normSum, normSum, ih, hiter k, P.map_add_left]

private lemma normSum_isCocycle1 {d : ℕ} {M : Type} [AddCommGroup M]
    (SM : CyclicMod d M) (m : M) (hm : normSum SM d m = 0) :
    IsCocycle1 SM (fun a => normSum SM a.1 m) := by
  intro a b
  by_cases hab : a.1 + b.1 < d
  · simp only [Nat.mod_eq_of_lt hab]
    exact normSum_add SM a.1 b.1 m
  · have hmod : (a.1 + b.1) % d = a.1 + b.1 - d := by
      have : a.1 + b.1 < d + d := Nat.add_lt_add a.2 b.2
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsum : a.1 + b.1 = d + (a.1 + b.1) % d := by omega
    have hns : normSum SM (a.1 + b.1) m = normSum SM ((a.1 + b.1) % d) m := by
      conv_lhs => rw [hsum]
      rw [normSum_add, hm, zero_add]
      simp only [iterAct, SM.iter_d]
    dsimp only
    rw [← hns]
    exact normSum_add SM a.1 b.1 m

theorem OMA.solution : type_of% @OMA.S_mo_486520.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd A _ SA π hπ
    exact ⟨kaletha_isCocycle2 SA π hπ, kaletha_isCoboundary2_iff hd SA π⟩
  · intro d hd2 A _ SA π v hv_add hv_act hv_pi hcob
    rcases (kaletha_isCoboundary2_iff (by omega) SA π).mp hcob with ⟨u, hu⟩
    have hv_iter : ∀ k (x : A), v (iterAct SA k x) = v x := by
      intro k x
      induction k with
      | zero => rfl
      | succ k ih => rw [iterAct_succ, hv_act, ih]
    have hv_norm : ∀ k (x : A), v (normSum SA k x) = (k : ℤ) * v x := by
      intro k x
      induction k with
      | zero =>
        have h0 := hv_add 0 0
        rw [add_zero] at h0
        simp only [normSum, Nat.cast_zero, zero_mul]
        omega
      | succ k ih =>
        rw [normSum, hv_add, ih, hv_iter k x]
        push_cast
        have : ((k : ℤ) + 1) * v x = (k : ℤ) * v x + v x := by
          rw [add_mul, one_mul]
        exact this.symm
    have h1 : (1 : ℤ) = (d : ℤ) * v u := by
      rw [← hv_pi, ← hu, hv_norm d u]
    have hd_ge2 : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd2
    have hvu_cases : v u ≤ 0 ∨ 1 ≤ v u := by omega
    rcases hvu_cases with hle | hge
    · have : (d : ℤ) * v u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
    · have : (2 : ℤ) ≤ (d : ℤ) * v u := by
        calc
          (2 : ℤ) = 2 * 1 := by omega
          _ ≤ (d : ℤ) * v u := mul_le_mul hd_ge2 hge (by omega) (by omega)
      omega
  · intro d hd M A T _ _ _ SM SA ST P π hπ
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      have hnormT : normSum ST d (P.pair m π) = 0 := by
        rw [normSum_pair P π hπ m d, hm]
        have h0 := P.map_add_left 0 0 π
        rw [add_zero] at h0
        simpa using h0.symm
      exact normSum_isCocycle1 ST (P.pair m π) hnormT
    · intro m₁ m₂ a
      simp only [explicitTN, P.map_add_left, normSum_map_add]
    · intro x
      refine ⟨P.pair x π, fun a => ?_⟩
      simp only [explicitTN]
      have hsub : P.pair (SM.act x - x) π = ST.act (P.pair x π) - P.pair x π := by
        have h1 := P.map_add_left (SM.act x - x) x π
        rw [sub_add_cancel] at h1
        rw [P.equivariant, hπ]
        exact eq_sub_of_add_eq h1.symm
      rw [hsub, normSum_telescope]
  · intro d hd M _ SM
    refine ⟨fun m hm => normSum_isCocycle1 SM m hm, ?_, ?_⟩
    · intro c hc
      by_cases hd1 : d = 1
      · subst hd1
        have hc0 : c ⟨0, by decide⟩ = 0 := by
          have h00 := hc ⟨0, by decide⟩ ⟨0, by decide⟩
          simp [iterAct] at h00
          exact h00
        refine ⟨0, ⟨normSum_one SM 0, fun a => ?_⟩, ?_⟩
        · have ha : a = ⟨0, by decide⟩ := Fin.ext (by omega)
          rw [ha, hc0]; rfl
        · rintro m ⟨hm, _⟩
          rwa [normSum_one] at hm
      · have hd2 : 1 < d := by omega
        have hc0 : c ⟨0, hd⟩ = 0 := by
          have h00 := hc ⟨0, hd⟩ ⟨0, hd⟩
          simp [iterAct] at h00
          exact h00
        let m := c ⟨1, hd2⟩
        have hck : ∀ k (hk : k < d), c ⟨k, hk⟩ = normSum SM k m := by
          intro k
          induction k with
          | zero => intro hk; simpa [normSum] using hc0
          | succ k ih =>
            intro hk
            have hk' : k < d := by omega
            have hstep := hc ⟨k, hk'⟩ ⟨1, hd2⟩
            have hfin : (⟨(k + 1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk')⟩ : Fin d) = ⟨k + 1, hk⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hk)
            rw [hfin, ih hk'] at hstep
            rw [normSum]
            exact hstep
        have hnorm0 : normSum SM d m = 0 := by
          have hlast := hc ⟨d - 1, by omega⟩ ⟨1, hd2⟩
          have hmod0 : (d - 1 + 1) % d = 0 := by
            have : d - 1 + 1 = d := by omega
            rw [this, Nat.mod_self]
          have hfin0 : (⟨(d - 1 + 1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le (d - 1)) (by omega))⟩ : Fin d) = ⟨0, hd⟩ :=
            Fin.ext hmod0
          rw [hfin0, hc0, hck (d - 1) (by omega)] at hlast
          have hdeq : d = (d - 1) + 1 := by omega
          have hns : normSum SM d m = normSum SM (d - 1 + 1) m := congrArg (fun k => normSum SM k m) hdeq
          rw [hns, normSum]
          simpa [m] using hlast.symm
        refine ⟨m, ⟨hnorm0, fun a => hck a.1 a.2⟩, ?_⟩
        rintro m' ⟨_, hm'⟩
        have h1 := hm' ⟨1, hd2⟩
        rw [normSum_one] at h1
        exact h1.symm
    · intro m hm
      constructor
      · rintro ⟨x, hx⟩
        by_cases hd1 : d = 1
        · subst hd1
          rw [normSum_one] at hm
          refine ⟨0, ?_⟩
          rw [hm, act_zero, sub_self]
        · have hd2 : 1 < d := by omega
          refine ⟨x, ?_⟩
          have h1 := hx ⟨1, hd2⟩
          simpa [normSum, iterAct] using h1
      · rintro ⟨x, rfl⟩
        exact ⟨x, fun a => normSum_telescope SM a.1 x⟩
