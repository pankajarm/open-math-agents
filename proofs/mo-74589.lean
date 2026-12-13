import OMAStatements.S_mo_74589
import Mathlib
-- Credit: @pankajarm

open Polynomial

namespace OMA.S_mo_74589.Pf

theorem finSumNat_eq (m : ℕ) (f : Fin m → ℕ) : finSumNat m f = ∑ i, f i := by
  induction m with
  | zero => simp [finSumNat]
  | succ m ih => rw [finSumNat, ih, Fin.sum_univ_castSucc]; rfl

theorem finMaxNat_ge (M : ℕ) (f : Fin M → ℕ) (i : Fin M) : f i ≤ finMaxNat M f := by
  induction M with
  | zero => exact i.elim0
  | succ M ih =>
    rw [finMaxNat]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_trans (le_refl _) (le_max_right _ _)
    · exact le_trans (ih (fun i => f i.castSucc) j) (le_max_left _ _)

theorem nmax (a b : ℕ) : Nat.max a b = max a b := rfl

theorem finMaxNat_attained (M : ℕ) (hM : 0 < M) (f : Fin M → ℕ) :
    ∃ i, finMaxNat M f = f i := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [finMaxNat]
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      refine ⟨⟨0, by omega⟩, ?_⟩
      simp [finMaxNat]
    · obtain ⟨j, hj⟩ := ih h (fun i => f i.castSucc)
      rcases le_total (finMaxNat M (fun i => f i.castSucc)) (f ⟨M, Nat.lt_succ_self M⟩) with h2 | h2
      · exact ⟨_, by rw [nmax, max_eq_right h2]⟩
      · exact ⟨j.castSucc, by rw [nmax, max_eq_left h2, hj]⟩

theorem mul_finMaxNat_le (M c B : ℕ) (f : Fin M → ℕ) (h : ∀ i, c * f i ≤ B) :
    c * finMaxNat M f ≤ B := by
  induction M with
  | zero => simp [finMaxNat]
  | succ M ih =>
    rw [finMaxNat]
    rcases le_total (finMaxNat M (fun i => f i.castSucc)) (f ⟨M, Nat.lt_succ_self M⟩) with h2 | h2
    · rw [nmax, max_eq_right h2]; exact h _
    · rw [nmax, max_eq_left h2]; exact ih _ (fun i => h _)

theorem prime_of (p : ℕ) (hp : IsPrimeMod p) : p.Prime := by
  rw [Nat.prime_iff]
  refine ⟨by have := hp.1; omega, ?_, ?_⟩
  · rw [Nat.isUnit_iff]; have := hp.1; omega
  · intro a b h
    rw [Nat.dvd_iff_mod_eq_zero] at h
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    exact hp.2 a b h

theorem evalPolyMod_lt (p : ℕ) (hp : 0 < p) (cs : List ℕ) (x : ℕ) : evalPolyMod p cs x < p := by
  cases cs with
  | nil => simpa [evalPolyMod]
  | cons c rest => exact Nat.mod_lt _ hp

noncomputable def toPoly (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | c :: rest => C (c : ZMod p) + X * toPoly p rest

theorem eval_cast (p : ℕ) (cs : List ℕ) (x : ℕ) :
    ((evalPolyMod p cs x : ℕ) : ZMod p) = (toPoly p cs).eval (x : ZMod p) := by
  induction cs with
  | nil => simp [evalPolyMod, toPoly]
  | cons c rest ih =>
    rw [evalPolyMod, toPoly, ZMod.natCast_mod]
    push_cast
    rw [ih]
    simp

theorem natDegree_toPoly (p : ℕ) (cs : List ℕ) : (toPoly p cs).natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [toPoly]
  | cons c rest ih =>
    rw [toPoly]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · cases rest with
      | nil => simp [toPoly]
      | cons c' r' =>
        refine le_trans natDegree_mul_le ?_
        have := natDegree_X_le (R := ZMod p)
        simp only [List.length_cons] at ih ⊢; omega

theorem allZero_of (p : ℕ) [Fact p.Prime] (cs : List ℕ) (h : toPoly p cs = 0) : allZeroMod p cs := by
  induction cs with
  | nil => trivial
  | cons c rest ih =>
    rw [toPoly] at h
    have h0 : (c : ZMod p) = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 0) h
      simpa using this
    refine ⟨?_, ih ?_⟩
    · have := (ZMod.natCast_eq_natCast_iff' c 0 p).1 (by simpa using h0)
      simpa using this
    · rw [h0, C_0, zero_add] at h
      rcases mul_eq_zero.1 h with h1 | h1
      · exact absurd h1 X_ne_zero
      · exact h1

theorem card_le_of_roots (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (hf : f ≠ 0)
    (A : Finset (Fin p)) (hA : ∀ r ∈ A, f.eval ((r.val : ℕ) : ZMod p) = 0) :
    A.card ≤ f.natDegree := by
  have hinj : Set.InjOn (fun r : Fin p => ((r.val : ℕ) : ZMod p)) A := by
    intro a _ b _ h
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_degree_of_subset_roots
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
  exact (mem_roots hf).2 (hA r hr)

theorem countFin_eq (p : ℕ) (P : Fin p → Bool) :
    countFin p P = (Finset.univ.filter (fun r => P r = true)).card := by
  rw [countFin, finSumNat_eq, Finset.card_filter]

theorem part1 (p d : ℕ) (cs : List ℕ) (hp : IsPrimeMod p) (hl : cs.length ≤ d + 1)
    (hz : ¬ allZeroMod p cs) :
    countFin p (fun r => decide (evalPolyMod p cs r.val = 0)) ≤ d := by
  have : Fact p.Prime := ⟨prime_of p hp⟩
  have hne : toPoly p cs ≠ 0 := fun h => hz (allZero_of p cs h)
  rw [countFin_eq]
  refine le_trans (card_le_of_roots p _ hne _ ?_) (le_trans (natDegree_toPoly p cs) (by omega))
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr
  rw [← eval_cast, hr]
  simp


theorem step_sum (p n d : ℕ) (f : Fin p → ℕ) (A : Finset (Fin p)) (hA : A.card ≤ d)
    (h1 : ∀ r, f r ≤ p ^ n) (h2 : ∀ r, r ∉ A → p * f r ≤ n * d * p ^ n) :
    p * ∑ r, f r ≤ (n + 1) * d * p ^ (n + 1) := by
  have key : ∀ r, p * f r ≤ (if r ∈ A then p ^ (n + 1) else 0) + n * d * p ^ n := by
    intro r
    by_cases hr : r ∈ A
    · rw [if_pos hr]
      have : p * f r ≤ p * p ^ n := Nat.mul_le_mul_left _ (h1 r)
      exact le_trans this (by rw [pow_succ, mul_comm]; exact Nat.le_add_right _ _)
    · rw [if_neg hr, zero_add]; exact h2 r hr
  rw [Finset.mul_sum]
  calc ∑ r, p * f r ≤ ∑ r, ((if r ∈ A then p ^ (n + 1) else 0) + n * d * p ^ n) :=
        Finset.sum_le_sum (fun r _ => key r)
    _ = A.card * p ^ (n + 1) + p * (n * d * p ^ n) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [smul_eq_mul]
    _ ≤ d * p ^ (n + 1) + p * (n * d * p ^ n) := by gcongr
    _ = (n + 1) * d * p ^ (n + 1) := by ring

theorem boolSum_lt (p : ℕ) (hp : 1 < p) (n : ℕ) (g : CoinVec p n → ℕ) : boolSum p hp n g < p := by
  cases n <;> exact Nat.mod_lt _ (by omega)

theorem sound_step (p d n : ℕ) (hp : IsPrimeMod p) (g : CoinVec p (n + 1) → ℕ) (H : ℕ)
    (hg : HasIndivDeg p d hp.1 (n + 1) g) (hb : boolSum p hp.1 (n + 1) g ≠ H % p)
    (s : List ℕ) (hs : s.length ≤ d + 1)
    (hsH : (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p)
    (f : Fin p → ℕ) (h1 : ∀ r, f r ≤ p ^ n)
    (h2 : ∀ r : Fin p, boolSum p hp.1 n (fun r' => g (r, r')) ≠ evalPolyMod p s r.val % p →
      p * f r ≤ n * d * p ^ n) :
    p * finSumNat p f ≤ (n + 1) * d * p ^ (n + 1) := by
  have : Fact p.Prime := ⟨prime_of p hp⟩
  obtain ⟨⟨q, hq, hqe⟩, _⟩ := hg
  have hp0 : 0 < p := by have := hp.1; omega
  rw [finSumNat_eq]
  apply step_sum p n d f
    (Finset.univ.filter (fun r : Fin p => evalPolyMod p s r.val = evalPolyMod p q r.val)) _ h1
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    apply h2
    rw [← hqe r, Nat.mod_eq_of_lt (evalPolyMod_lt p hp0 s _)]
    exact fun h => hr h.symm
  · have hne : toPoly p s - toPoly p q ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      have e : ∀ x : ℕ, evalPolyMod p s x = evalPolyMod p q x := by
        intro x
        have := eval_cast p s x
        rw [h, ← eval_cast] at this
        have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
        rwa [Nat.mod_eq_of_lt (evalPolyMod_lt p hp0 _ _),
          Nat.mod_eq_of_lt (evalPolyMod_lt p hp0 _ _)] at this
      apply hb
      rw [← hsH, e 0, e 1, boolSum, ← hqe, ← hqe]
    refine le_trans (card_le_of_roots p _ hne _ ?_) ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [eval_sub, ← eval_cast, ← eval_cast, hr, sub_self]
    · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans (natDegree_toPoly p s) (by omega)
      · exact le_trans (natDegree_toPoly p q) (by omega)

theorem sc_le (p d : ℕ) : ∀ (n : ℕ) (g : CoinVec p n → ℕ) (H : ℕ) (P : SumCheckProver p n),
    sumCheckCount p d n g H P ≤ p ^ n := by
  intro n
  induction n with
  | zero =>
    intro g H P
    simp only [sumCheckCount]
    split_ifs <;> simp
  | succ n ih =>
    intro g H P
    rcases P with ⟨s, next⟩
    simp only [sumCheckCount]
    split_ifs
    · rw [finSumNat_eq]
      calc ∑ r, sumCheckCount p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r)
          ≤ ∑ _r : Fin p, p ^ n := Finset.sum_le_sum (fun r _ => ih _ _ _)
        _ = p ^ (n + 1) := by simp [pow_succ, mul_comm]
    · simp

theorem sc_complete (p d : ℕ) (hp : IsPrimeMod p) : ∀ (n : ℕ) (g : CoinVec p n → ℕ) (H : ℕ),
    HasIndivDeg p d hp.1 n g → boolSum p hp.1 n g = H % p →
    ∃ P : SumCheckProver p n, sumCheckCount p d n g H P = p ^ n := by
  intro n
  induction n with
  | zero =>
    intro g H _ hb
    refine ⟨(), ?_⟩
    simp only [sumCheckCount]
    rw [if_pos (by simpa [boolSum] using hb)]
    rfl
  | succ n ih =>
    intro g H hg hb
    obtain ⟨⟨s, hs, hse⟩, hrest⟩ := hg
    have hnext : ∀ r : Fin p, ∃ P, sumCheckCount p d n (fun r' => g (r, r'))
        (evalPolyMod p s r.val) P = p ^ n := fun r =>
      ih _ _ (hrest r) (by rw [hse r, Nat.mod_eq_of_lt (boolSum_lt _ _ _ _)])
    choose next hnext using hnext
    have hc : (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p := by
      rw [← hb, boolSum, ← hse, ← hse]
    refine ⟨(s, next), ?_⟩
    simp only [sumCheckCount]
    rw [if_pos ⟨hs, hc⟩, finSumNat_eq]
    simp [hnext, pow_succ, mul_comm]

theorem sc_sound (p d : ℕ) (hp : IsPrimeMod p) : ∀ (n : ℕ) (g : CoinVec p n → ℕ) (H : ℕ),
    HasIndivDeg p d hp.1 n g → boolSum p hp.1 n g ≠ H % p →
    ∀ P : SumCheckProver p n, p * sumCheckCount p d n g H P ≤ n * d * p ^ n := by
  intro n
  induction n with
  | zero =>
    intro g H _ hb P
    simp only [sumCheckCount]
    rw [if_neg (by simpa [boolSum] using hb)]
    simp
  | succ n ih =>
    intro g H hg hb P
    rcases P with ⟨s, next⟩
    simp only [sumCheckCount]
    split_ifs with hc
    · exact sound_step p d n hp g H hg hb s hc.1 hc.2 _ (fun r => sc_le p d _ _ _ _)
        (fun r hr => ih _ _ (hg.2 r) hr (next r))
    · simp

theorem arith : ∀ (φ : QBF) (ρ : ℕ → Bool),
    arithQBF φ (fun v => if ρ v then 1 else 0) = if evalQBF φ ρ then 1 else 0 := by
  have e : ∀ (ρ : ℕ → Bool) (v : ℕ) (b : Bool),
      envSet (fun v => if ρ v then (1 : ℤ) else 0) v (if b then 1 else 0) =
        fun u => if envSet ρ v b u then 1 else 0 := by
    intro ρ v b
    funext u
    by_cases h : u = v <;> simp [envSet, h]
  have e0 : ∀ (ρ : ℕ → Bool) (v : ℕ), envSet (fun v => if ρ v then (1 : ℤ) else 0) v 0 =
      fun u => if envSet ρ v false u then 1 else 0 := fun ρ v => e ρ v false
  have e1 : ∀ (ρ : ℕ → Bool) (v : ℕ), envSet (fun v => if ρ v then (1 : ℤ) else 0) v 1 =
      fun u => if envSet ρ v true u then 1 else 0 := fun ρ v => e ρ v true
  intro φ
  induction φ with
  | var v => intro ρ; by_cases h : ρ v = true <;> simp [arithQBF, evalQBF, h]
  | not φ ih =>
    intro ρ
    simp only [arithQBF, evalQBF, ih]
    by_cases h1 : evalQBF φ ρ = true <;> simp [h1]
  | and φ ψ ih1 ih2 =>
    intro ρ
    simp only [arithQBF, evalQBF, ih1, ih2]
    by_cases h1 : evalQBF φ ρ = true <;> by_cases h2 : evalQBF ψ ρ = true <;> simp [h1, h2]
  | or φ ψ ih1 ih2 =>
    intro ρ
    simp only [arithQBF, evalQBF, ih1, ih2]
    by_cases h1 : evalQBF φ ρ = true <;> by_cases h2 : evalQBF ψ ρ = true <;> simp [h1, h2]
  | all v φ ih =>
    intro ρ
    simp only [arithQBF, evalQBF]
    rw [e0, e1, ih, ih]
    by_cases h1 : evalQBF φ (envSet ρ v false) = true <;>
      by_cases h2 : evalQBF φ (envSet ρ v true) = true <;> simp [h1, h2]
  | ex v φ ih =>
    intro ρ
    simp only [arithQBF, evalQBF]
    rw [e0, e1, ih, ih]
    by_cases h1 : evalQBF φ (envSet ρ v false) = true <;>
      by_cases h2 : evalQBF φ (envSet ρ v true) = true <;> simp [h1, h2]

theorem shamir (f : ℤ → ℤ) :
    shamirLin f 0 = f 0 ∧ shamirLin f 1 = f 1 ∧
      ∃ a b : ℤ, ∀ x : ℤ, shamirLin f x = a + b * x :=
  ⟨by simp [shamirLin], by simp [shamirLin], f 0, f 1 - f 0, fun x => by simp only [shamirLin]; ring⟩


theorem am_le_opt (R M : ℕ) : ∀ (k : ℕ) (V : AMVerifier R M k) (P : AMProver R M k),
    amCount R M k V P ≤ amOptCount R M k V := by
  intro k
  induction k with
  | zero => intro V P; simp [amCount, amOptCount]
  | succ k ih =>
    intro V P
    rcases P with ⟨m, next⟩
    simp only [amCount, amOptCount]
    refine le_trans ?_ (finMaxNat_ge _ _ m)
    rw [finSumNat_eq, finSumNat_eq]
    exact Finset.sum_le_sum (fun r _ => ih _ _)

theorem am_opt_attained (R M : ℕ) (hM : 0 < M) : ∀ (k : ℕ) (V : AMVerifier R M k),
    ∃ P : AMProver R M k, amCount R M k V P = amOptCount R M k V := by
  intro k
  induction k with
  | zero => intro V; exact ⟨(), rfl⟩
  | succ k ih =>
    intro V
    obtain ⟨m, hm⟩ := finMaxNat_attained M hM
      (fun m => finSumNat R (fun r => amOptCount R M k (V m r)))
    choose next hnext using fun r => ih (V m r)
    refine ⟨(m, next), ?_⟩
    simp only [amCount, amOptCount]
    rw [hm]
    simp only [hnext]

theorem amOpt_le_pow (R M : ℕ) : ∀ (k : ℕ) (V : AMVerifier R M k), amOptCount R M k V ≤ R ^ k := by
  intro k
  induction k with
  | zero => intro V; simp only [amOptCount]; cases (V : Bool) <;> simp
  | succ k ih =>
    intro V
    simp only [amOptCount]
    have := mul_finMaxNat_le M 1 (R ^ (k + 1))
      (fun m => finSumNat R (fun r => amOptCount R M k (V m r))) ?_
    · simpa using this
    · intro m
      rw [one_mul, finSumNat_eq]
      calc ∑ r, amOptCount R M k (V m r) ≤ ∑ _r : Fin R, R ^ k :=
            Finset.sum_le_sum (fun r _ => ih _)
        _ = R ^ (k + 1) := by simp [pow_succ, mul_comm]

theorem amReject_opt (R M : ℕ) : ∀ k : ℕ, amOptCount R M k (amReject R M k) = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [amOptCount, amReject]
    have := mul_finMaxNat_le M 1 0
      (fun _ => finSumNat R (fun _ => amOptCount R M k (amReject R M k))) ?_
    · simpa using this
    · intro m
      rw [one_mul, finSumNat_eq, ih]
      simp

theorem decodePoly_length (p : ℕ) : ∀ (len code : ℕ), (decodePoly p len code).length = len := by
  intro len
  induction len with
  | zero => intro code; rfl
  | succ len ih => intro code; simp [decodePoly, ih]

theorem encode (p : ℕ) (hp : 0 < p) : ∀ (len : ℕ) (s : List ℕ), s.length ≤ len →
    ∃ m, m < p ^ len ∧ ∀ x, evalPolyMod p (decodePoly p len m) x = evalPolyMod p s x := by
  intro len
  induction len with
  | zero =>
    intro s hs
    have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨0, by simp, fun x => rfl⟩
  | succ len ih =>
    have aux : ∀ (c : ℕ) (rest : List ℕ), rest.length ≤ len →
        ∃ m, m < p ^ (len + 1) ∧
          ∀ x, evalPolyMod p (decodePoly p (len + 1) m) x = evalPolyMod p (c :: rest) x := by
      intro c rest hr
      obtain ⟨m', hm', he⟩ := ih rest hr
      refine ⟨c % p + p * m', ?_, ?_⟩
      · have h1 := Nat.mod_lt c hp
        have h2 : p * (m' + 1) ≤ p * p ^ len := Nat.mul_le_mul_left _ hm'
        rw [pow_succ]
        nlinarith
      · intro x
        have h1 : (c % p + p * m') % p = c % p := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
        have h2 : (c % p + p * m') / p = m' := by
          rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), zero_add]
        rw [decodePoly, evalPolyMod, evalPolyMod, h1, h2, he x, Nat.mod_add_mod]
    intro s hs
    cases s with
    | nil =>
      obtain ⟨m, hm, he⟩ := aux 0 [] (by simp)
      exact ⟨m, hm, fun x => by rw [he x]; simp [evalPolyMod]⟩
    | cons c rest => exact aux c rest (by simpa using hs)

theorem am_complete (p d : ℕ) (hp : IsPrimeMod p) : ∀ (n : ℕ) (g : CoinVec p n → ℕ) (H : ℕ),
    HasIndivDeg p d hp.1 n g → boolSum p hp.1 n g = H % p →
    amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H) = p ^ n := by
  have hp0 : 0 < p := by have := hp.1; omega
  intro n
  induction n with
  | zero =>
    intro g H _ hb
    simp only [sumCheckAMVerifier, amOptCount]
    rw [decide_eq_true (by simpa [boolSum] using hb)]
    rfl
  | succ n ih =>
    intro g H hg hb
    obtain ⟨⟨s, hs, hse⟩, hrest⟩ := hg
    obtain ⟨m, hm, he⟩ := encode p hp0 (d + 1) s hs
    apply le_antisymm (amOpt_le_pow _ _ _ _)
    simp only [amOptCount]
    refine le_trans ?_ (finMaxNat_ge _ _ ⟨m, hm⟩)
    have hc : (evalPolyMod p (decodePoly p (d + 1) m) 0 +
        evalPolyMod p (decodePoly p (d + 1) m) 1) % p = H % p := by
      rw [he, he, ← hb, boolSum, ← hse, ← hse]
    have hr : ∀ r : Fin p, amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n
        (fun r' => g (r, r')) (evalPolyMod p (decodePoly p (d + 1) m) r.val)) = p ^ n :=
      fun r => ih _ _ (hrest r) (by rw [he, hse r, Nat.mod_eq_of_lt (boolSum_lt _ _ _ _)])
    simp only [sumCheckAMVerifier, hc, if_true, ite_true, hr, finSumNat_eq]
    simp [pow_succ, mul_comm]

theorem am_sound (p d : ℕ) (hp : IsPrimeMod p) : ∀ (n : ℕ) (g : CoinVec p n → ℕ) (H : ℕ),
    HasIndivDeg p d hp.1 n g → boolSum p hp.1 n g ≠ H % p →
    p * amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H) ≤ n * d * p ^ n := by
  intro n
  induction n with
  | zero =>
    intro g H _ hb
    simp only [sumCheckAMVerifier, amOptCount]
    rw [decide_eq_false (by simpa [boolSum] using hb)]
    simp
  | succ n ih =>
    intro g H hg hb
    simp only [amOptCount]
    apply mul_finMaxNat_le
    intro m
    by_cases hc : (evalPolyMod p (decodePoly p (d + 1) m.val) 0 +
        evalPolyMod p (decodePoly p (d + 1) m.val) 1) % p = H % p
    · simp only [sumCheckAMVerifier, hc, if_true]
      exact sound_step p d n hp g H hg hb _ (by rw [decodePoly_length]) hc _
        (fun r => amOpt_le_pow _ _ _ _) (fun r hr => ih _ _ (hg.2 r) hr)
    · simp only [sumCheckAMVerifier, hc, if_false, amReject_opt, finSumNat_eq]
      simp

end OMA.S_mo_74589.Pf

open OMA.S_mo_74589 in
theorem OMA.solution : type_of% @OMA.S_mo_74589.main :=
  ⟨fun p d cs hp hl hz => Pf.part1 p d cs hp hl hz,
   fun p d n hp g H hg =>
    ⟨fun hb => Pf.sc_complete p d hp n g H hg hb, fun hb P => Pf.sc_sound p d hp n g H hg hb P⟩,
   ⟨Pf.arith, Pf.shamir⟩,
   ⟨fun R M k hM V => ⟨Pf.am_le_opt R M k V, Pf.am_opt_attained R M hM k V⟩,
    fun p d n hp g H hg =>
      ⟨fun hb => Pf.am_complete p d hp n g H hg hb, fun hb => Pf.am_sound p d hp n g H hg hb⟩⟩⟩
