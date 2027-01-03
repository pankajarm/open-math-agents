import OMAStatements.S_oeis_a001177_c2

/-!
# Proof of OEIS A001177 (complete edition)

Credit: `@pankajarm`; extending `oeis-a001177` by `@marcusbuffett` (statement PR 52359),
`@agchua` (original A232656 proof PR 33793), `@SulkBash` (first proof PR 53275),
`@AlfredMelson` (shortener PR 119764), and `@vavo` (shortener on main, PR 202020, whose
orbit-counting proof of Kleinwaks's identity is adapted below).
-/

namespace A001177C2

open OMA.S_oeis_a001177_c2

private lemma entry_exists (d : ℕ) (hd : 1 ≤ d) : ∃ k : ℕ, 1 ≤ k ∧ d ∣ Nat.fib k := by
  have : NeZero d := ⟨by omega⟩
  let T : ZMod d × ZMod d → ZMod d × ZMod d := fun p => (p.2, p.1 + p.2)
  let Tinv : ZMod d × ZMod d → ZMod d × ZMod d := fun p => (p.2 - p.1, p.1)
  have hT_left : Function.LeftInverse Tinv T := by
    intro ⟨x, y⟩
    dsimp [T, Tinv]
    congr 1
    ring
  have hT_inj : Function.Injective T := hT_left.injective
  have hT_iter : ∀ k : ℕ, T^[k] (0, 1) = ((Nat.fib k : ZMod d), (Nat.fib (k + 1) : ZMod d)) := by
    intro k
    induction k with
    | zero => simp [Nat.fib_zero, Nat.fib_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp [T]
      rw [Nat.fib_add_two]
      push_cast
      rfl
  obtain ⟨k, hk, hper⟩ := hT_inj.mem_periodicPts (0, 1)
  refine ⟨k, hk, ?_⟩
  have h := congrArg Prod.fst hper.eq
  rw [hT_iter] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

private lemma entryPoint_spec (d : ℕ) (hd : 1 ≤ d) :
    1 ≤ entryPoint d ∧ d ∣ Nat.fib (entryPoint d) := by
  classical
  have hex := entry_exists d hd
  unfold entryPoint
  rw [dif_pos hex]
  exact Nat.find_spec hex

private lemma entryPoint_min (d k : ℕ) (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hklt : k < entryPoint d) :
    ¬ (d ∣ Nat.fib k) := by
  classical
  have hex := entry_exists d hd
  unfold entryPoint at hklt
  rw [dif_pos hex] at hklt
  have hmin := Nat.find_min hex hklt
  intro hdvd
  exact hmin ⟨hk1, hdvd⟩

private lemma parent_main : ∀ n : ℕ, 1 ≤ n →
    a n = ∑ d ∈ n.divisors, Nat.totient d * entryPoint d := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  let step : ZMod n × ZMod n → ZMod n × ZMod n := fun p => (p.2, p.1 + p.2)
  let invStep : ZMod n × ZMod n → ZMod n × ZMod n := fun p => (p.2 - p.1, p.1)
  have hLeft : Function.LeftInverse invStep step := by
    intro ⟨x, y⟩; dsimp [step, invStep]; congr 1; ring
  have hRight : Function.RightInverse invStep step := by
    intro ⟨x, y⟩; dsimp [step, invStep]; congr 1; ring
  have hstep_inj : Function.Injective step := hLeft.injective
  have hstep_inv : ∀ k p, step^[k] (invStep^[k] p) = p := fun k p => hRight.iterate k p
  have hinv_step : ∀ k p, invStep^[k] (step^[k] p) = p := fun k p => hLeft.iterate k p
  have hstep_fibLike : ∀ x y k : ℕ,
      step^[k] ((x : ZMod n), (y : ZMod n)) = ((fibLike x y k : ZMod n), (fibLike x y (k + 1) : ZMod n)) := by
    intro x y k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]; dsimp [step]; simp only [fibLike, Nat.cast_add]
  have hstep_zero : ∀ (c : ZMod n) (k : ℕ),
      step^[k] (0, c) = (c * (Nat.fib k : ZMod n), c * (Nat.fib (k + 1) : ZMod n)) := by
    intro c k
    induction k with
    | zero => simp [Nat.fib_zero, Nat.fib_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]; dsimp [step]; rw [Nat.fib_add_two]; push_cast; congr 1; ring
  let dFun : ZMod n → ℕ := fun c => n / Nat.gcd n c.val
  have hdFun_pos : ∀ c : ZMod n, 1 ≤ dFun c := by
    intro c; dsimp [dFun]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n c.val))
      (Nat.gcd_pos_of_pos_left c.val (by omega))
  have hmul_fib_zero : ∀ (c : ZMod n) (k : ℕ),
      c * (Nat.fib k : ZMod n) = 0 ↔ dFun c ∣ Nat.fib k := by
    intro c k
    have hcast : c * (Nat.fib k : ZMod n) = ((c.val * Nat.fib k : ℕ) : ZMod n) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.natCast_eq_zero_iff]
    dsimp [dFun]
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left n c.val)
      (Nat.gcd_pos_of_pos_left _ (by omega)), Nat.dvd_gcd_mul_iff_dvd_mul]
  classical
  let S : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n).filter (fun p => ∃ k : ℕ, n ∣ fibLike p.1 p.2 k)
  let T : Finset (Σ c : ZMod n, ℕ) :=
    Finset.univ.sigma (fun c : ZMod n => Finset.range (entryPoint (dFun c)))
  have ha_eq : a n = S.card := rfl
  have hcard_bij : T.card = S.card := by
    refine Finset.card_bij (fun ck _ => ((step^[ck.2] (0, ck.1)).1.val, (step^[ck.2] (0, ck.1)).2.val)) ?_ ?_ ?_
    · intro ⟨c, k⟩ hck
      simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hck
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, entryPoint (dFun c) - k, ?_⟩
      apply (ZMod.natCast_eq_zero_iff _ n).mp
      have hst := hstep_fibLike (step^[k] (0, c)).1.val (step^[k] (0, c)).2.val (entryPoint (dFun c) - k)
      have hfst := congrArg Prod.fst hst
      simp only [ZMod.natCast_zmod_val, Prod.mk.eta] at hfst
      rw [← hfst, ← Function.iterate_add_apply, show entryPoint (dFun c) - k + k = entryPoint (dFun c) by omega,
        hstep_zero]
      exact (hmul_fib_zero c (entryPoint (dFun c))).mpr (entryPoint_spec (dFun c) (hdFun_pos c)).2
    · intro ⟨c1, k1⟩ h1 ⟨c2, k2⟩ h2 hfeq
      simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at h1 h2
      have hst : step^[k1] (0, c1) = step^[k2] (0, c2) := by
        have h1' := congrArg (fun x : ℕ => (x : ZMod n)) (congrArg Prod.fst hfeq)
        have h2' := congrArg (fun x : ℕ => (x : ZMod n)) (congrArg Prod.snd hfeq)
        simp only [ZMod.natCast_zmod_val] at h1' h2'
        exact Prod.ext h1' h2'
      have hle_case : ∀ (a1 a2 : ZMod n) (j1 j2 : ℕ),
          j1 < entryPoint (dFun a1) → j2 < entryPoint (dFun a2) → j1 ≤ j2 →
          step^[j1] (0, a1) = step^[j2] (0, a2) → a1 = a2 ∧ j1 = j2 := by
        intro a1 a2 j1 j2 _ hj2 hle heq
        rw [show j2 = j1 + (j2 - j1) by omega, Function.iterate_add_apply] at heq
        have h0 : (0, a1) = step^[j2 - j1] (0, a2) := (hstep_inj.iterate j1) heq
        have hfst : a2 * (Nat.fib (j2 - j1) : ZMod n) = 0 := by
          have := congrArg Prod.fst h0; rw [hstep_zero] at this; exact this.symm
        have hdvd : dFun a2 ∣ Nat.fib (j2 - j1) := (hmul_fib_zero a2 (j2 - j1)).mp hfst
        have hj_eq : j1 = j2 := by
          by_contra hne
          exact entryPoint_min (dFun a2) (j2 - j1) (hdFun_pos a2) (by omega) (by omega) hdvd
        subst hj_eq
        simp only [Nat.sub_self, Function.iterate_zero, id_eq] at h0
        exact ⟨congrArg Prod.snd h0, rfl⟩
      rcases le_total k1 k2 with hle | hle
      · obtain ⟨hc, hk⟩ := hle_case c1 c2 k1 k2 h1 h2 hle hst; subst hc; subst hk; rfl
      · obtain ⟨hc, hk⟩ := hle_case c2 c1 k2 k1 h2 h1 hle hst.symm; subst hc; subst hk; rfl
    · intro ⟨x, y⟩ hxy
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
      obtain ⟨⟨hx, hy⟩, ⟨m, hm⟩⟩ := hxy
      let q : ZMod n × ZMod n := ((x : ZMod n), (y : ZMod n))
      have hqm : (step^[m] q).1 = 0 := by
        dsimp [q]; rw [hstep_fibLike]; exact (ZMod.natCast_eq_zero_iff (fibLike x y m) n).mpr hm
      obtain ⟨L, hL1, hLp⟩ := hstep_inj.mem_periodicPts q
      have hex_inv : ∃ j : ℕ, (invStep^[j] q).1 = 0 := by
        refine ⟨(m + 1) * L - m, ?_⟩
        have hml : m ≤ (m + 1) * L := by nlinarith
        have hstep_eq : step^[(m + 1) * L - m] (step^[m] q) = q := by
          rw [← Function.iterate_add_apply, show (m + 1) * L - m + m = (m + 1) * L by omega]
          exact (hLp.const_mul (m + 1)).eq
        have hinv_eq : invStep^[(m + 1) * L - m] q = step^[m] q :=
          (congrArg (invStep^[(m + 1) * L - m]) hstep_eq).symm.trans (hinv_step _ _)
        rw [hinv_eq]; exact hqm
      let k := Nat.find hex_inv
      have hk_spec : (invStep^[k] q).1 = 0 := Nat.find_spec hex_inv
      let c : ZMod n := (invStep^[k] q).2
      have hinv_eq : invStep^[k] q = (0, c) := Prod.ext hk_spec rfl
      have hq_eq : step^[k] (0, c) = q := by rw [← hinv_eq, hstep_inv]
      have hk_lt : k < entryPoint (dFun c) := by
        by_contra hge
        have hle : entryPoint (dFun c) ≤ k := Nat.le_of_not_lt hge
        set r := entryPoint (dFun c)
        have hr1 : 1 ≤ r := (entryPoint_spec (dFun c) (hdFun_pos c)).1
        have hrdvd : dFun c ∣ Nat.fib r := (entryPoint_spec (dFun c) (hdFun_pos c)).2
        have hkr_lt : k - r < k := by omega
        have hinv_kr : invStep^[k - r] q = step^[r] (0, c) := by
          have h1 : q = step^[k - r] (step^[r] (0, c)) := by
            rw [← Function.iterate_add_apply, show k - r + r = k by omega]; exact hq_eq.symm
          rw [h1, hinv_step]
        have hzero : (invStep^[k - r] q).1 = 0 := by
          rw [hinv_kr, hstep_zero]; exact (hmul_fib_zero c r).mpr hrdvd
        exact Nat.find_min hex_inv hkr_lt hzero
      refine ⟨⟨c, k⟩, ?_, ?_⟩
      · simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and]; exact hk_lt
      · rw [hq_eq]; dsimp [q]; rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]
  rw [ha_eq, ← hcard_bij]
  simp only [T, Finset.card_sigma, Finset.card_range]
  have hmaps : ∀ c ∈ (Finset.univ : Finset (ZMod n)), dFun c ∈ n.divisors := by
    intro c _; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n c.val), by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun c => entryPoint (dFun c))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hinner : ∑ c ∈ Finset.univ.filter (fun c : ZMod n => dFun c = d), entryPoint (dFun c) =
      (Finset.univ.filter (fun c : ZMod n => dFun c = d)).card * entryPoint d := by
    rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2]), Finset.sum_const, smul_eq_mul]
  rw [hinner]; congr 1
  have order_eq (c : ZMod n) : dFun c = addOrderOf c := by
    simpa only [dFun, ZMod.natCast_zmod_val] using
      (ZMod.addOrderOf_coe c.val (by omega : n ≠ 0)).symm
  have hfilter : (Finset.univ.filter fun c : ZMod n => dFun c = d) =
      Finset.univ.filter (fun c : ZMod n => addOrderOf c = d) :=
    Finset.filter_congr fun c _ => by rw [order_eq c]
  rw [hfilter]
  exact IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod n) (by simpa only [ZMod.card] using hd_dvd)

/-! ### Divisibility characterization and coprime lcm law -/

private lemma dvd_fib_iff (n m : ℕ) (hn : 1 ≤ n) :
    n ∣ Nat.fib m ↔ entryPoint n ∣ m := by
  constructor
  · intro hnm
    by_cases hm : m = 0
    · subst hm; exact dvd_zero _
    · have hspec := entryPoint_spec n hn
      set g := Nat.gcd (entryPoint n) m
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
        intro h0
        have := Nat.gcd_eq_zero_iff.mp h0
        omega)
      have hg_le : g ≤ entryPoint n := Nat.gcd_le_left m (by omega)
      have hg_dvd_fib : n ∣ Nat.fib g := by
        rw [Nat.fib_gcd]
        exact Nat.dvd_gcd hspec.2 hnm
      have hg_eq : g = entryPoint n := by
        by_contra hne
        exact entryPoint_min n g hn hg_pos (lt_of_le_of_ne hg_le hne) hg_dvd_fib
      rw [← hg_eq]
      exact Nat.gcd_dvd_right (entryPoint n) m
  · intro hdiv
    exact (entryPoint_spec n hn).2.trans (Nat.fib_dvd _ _ hdiv)

private lemma entryPoint_eq_of_iff (n k : ℕ) (hn : 1 ≤ n)
    (hiff : ∀ m : ℕ, n ∣ Nat.fib m ↔ k ∣ m) : entryPoint n = k := by
  have h1 : k ∣ entryPoint n := (hiff (entryPoint n)).mp (entryPoint_spec n hn).2
  have h2 : entryPoint n ∣ k := (dvd_fib_iff n k hn).mp ((hiff k).mpr dvd_rfl)
  exact Nat.dvd_antisymm h2 h1

private lemma entryPoint_mul_coprime (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    entryPoint (m * n) = Nat.lcm (entryPoint m) (entryPoint n) := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  apply entryPoint_eq_of_iff (m * n) (Nat.lcm (entryPoint m) (entryPoint n)) hmn
  intro k
  rw [Nat.lcm_dvd_iff]
  exact ⟨fun h => ⟨(dvd_fib_iff m k hm).mp ((dvd_mul_right m n).trans h),
      (dvd_fib_iff n k hn).mp ((dvd_mul_left n m).trans h)⟩,
    fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd ((dvd_fib_iff m k hm).mpr h1)
      ((dvd_fib_iff n k hn).mpr h2)⟩

/-! ### Exact Fibonacci multiple expansion via the 2×2 Fibonacci matrix -/

private def fibMat : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]

private lemma fibMat_pow (n : ℕ) :
    fibMat ^ n = !![Nat.fib (n + 1), Nat.fib n; Nat.fib n, if n = 0 then 1 else Nat.fib (n - 1)] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [fibMat]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      cases k with
      | zero => simp [fibMat, Matrix.mul_apply, Fin.sum_univ_two]
      | succ m =>
        simp [fibMat, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]
        try ring

private lemma fibMat_pow_eq_linear (k : ℕ) (hk : 1 ≤ k) :
    fibMat ^ k = Nat.fib (k - 1) • (1 : Matrix (Fin 2) (Fin 2) ℕ) + Nat.fib k • fibMat := by
  rw [fibMat_pow k]
  have hne : k ≠ 0 := by omega
  have hadd : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, Nat.fib_add_two]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [fibMat, hne, hadd]

private lemma fib_mul_expansion (m k : ℕ) (hk : 1 ≤ k) :
    Nat.fib (m * k) =
      ∑ j ∈ Finset.range (m + 1),
        Nat.choose m j * Nat.fib (k - 1) ^ (m - j) * Nat.fib k ^ j * Nat.fib j := by
  have hcomm : Commute (Nat.fib k • fibMat) (Nat.fib (k - 1) • (1 : Matrix (Fin 2) (Fin 2) ℕ)) := by
    show _ * _ = _ * _
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_comm]
  have hpow : fibMat ^ (m * k) =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.fib k • fibMat) ^ j *
          (Nat.fib (k - 1) • (1 : Matrix (Fin 2) (Fin 2) ℕ)) ^ (m - j) *
          (m.choose j : Matrix (Fin 2) (Fin 2) ℕ) := by
    rw [mul_comm, pow_mul, fibMat_pow_eq_linear k hk, add_comm, hcomm.add_pow]
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ => M 0 1) hpow
  rw [fibMat_pow (m * k)] at h01
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.sum_apply] at h01
  rw [h01]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcast : (m.choose j : Matrix (Fin 2) (Fin 2) ℕ) = m.choose j • (1 : Matrix (Fin 2) (Fin 2) ℕ) := by
    simp
  rw [hcast, smul_pow, smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, fibMat_pow j]
  simp only [smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### Prime-power lifting (Wall 1960) -/

private lemma fib_pos_of_pos (k : ℕ) (hk : 1 ≤ k) : 0 < Nat.fib k :=
  Nat.fib_pos.mpr hk

private lemma padicValNat_fib_mul_odd_prime (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hdvd : p ∣ Nat.fib k) :
    padicValNat p (Nat.fib (p * k)) = padicValNat p (Nat.fib k) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (Nat.fib k)
  have hfk_ne : Nat.fib k ≠ 0 := (fib_pos_of_pos k hk).ne'
  have hv_pos : 1 ≤ v := one_le_padicValNat_of_dvd hfk_ne hdvd
  have hpv_dvd : p ^ v ∣ Nat.fib k := pow_padicValNat_dvd
  have hpv1_ndvd : ¬ (p ^ (v + 1) ∣ Nat.fib k) := by
    intro h
    have hle : v + 1 ≤ v := (padicValNat_dvd_iff_le hfk_ne).mp h
    omega
  have hcop : ¬ (p ∣ Nat.fib (k - 1)) := by
    intro h
    have hgcd : Nat.gcd (Nat.fib (k - 1)) (Nat.fib k) = 1 := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [← Nat.fib_coprime_fib_succ (k - 1)]
      rw [← this]
    have hd1 : p ∣ 1 := hgcd ▸ Nat.dvd_gcd h hdvd
    exact hp.not_dvd_one hd1
  have hexp := fib_mul_expansion p k hk
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hsplit : Nat.fib (p * k) =
      p * Nat.fib (k - 1) ^ (p - 1) * Nat.fib k +
      ∑ j ∈ (Finset.range (p + 1)).erase 1,
        Nat.choose p j * Nat.fib (k - 1) ^ (p - j) * Nat.fib k ^ j * Nat.fib j := by
    rw [hexp]
    have h1mem : 1 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h1mem]
    simp [Nat.choose_one_right, Nat.fib_one]
  have htail_dvd : p ^ (v + 2) ∣
      ∑ j ∈ (Finset.range (p + 1)).erase 1,
        Nat.choose p j * Nat.fib (k - 1) ^ (p - j) * Nat.fib k ^ j * Nat.fib j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj_ne1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
    have hj_lt : j < p + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    by_cases hj0 : j = 0
    · subst hj0; simp [Nat.fib_zero]
    · by_cases hjp : j = p
      · rw [hjp]
        have h1 : p ^ (v * p) ∣ Nat.fib k ^ p := by
          rw [pow_mul]; exact pow_dvd_pow_of_dvd hpv_dvd p
        have hle : v + 2 ≤ v * p := by nlinarith
        exact (pow_dvd_pow p hle).trans (h1.trans (by
          rw [mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
      · have hj_ge2 : 2 ≤ j := by omega
        have hj_ltp : j < p := by omega
        have hch : p ∣ Nat.choose p j := hp.dvd_choose_self (by omega) hj_ltp
        have hfkj : p ^ (v * j) ∣ Nat.fib k ^ j := by
          rw [pow_mul]; exact pow_dvd_pow_of_dvd hpv_dvd j
        have hprod : p ^ (1 + v * j) ∣ Nat.choose p j * Nat.fib k ^ j := by
          rw [pow_add, pow_one]; exact mul_dvd_mul hch hfkj
        have hle : v + 2 ≤ 1 + v * j := by nlinarith
        have hterm : Nat.choose p j * Nat.fib (k - 1) ^ (p - j) * Nat.fib k ^ j * Nat.fib j =
            (Nat.choose p j * Nat.fib k ^ j) * (Nat.fib (k - 1) ^ (p - j) * Nat.fib j) := by ring
        rw [hterm]
        exact (pow_dvd_pow p hle).trans (hprod.trans (dvd_mul_right _ _))
  have hmain_dvd : p ^ (v + 1) ∣ p * Nat.fib (k - 1) ^ (p - 1) * Nat.fib k := by
    rw [pow_succ', mul_assoc]
    exact mul_dvd_mul_left p (dvd_mul_of_dvd_right hpv_dvd _)
  have hmain_ndvd : ¬ (p ^ (v + 2) ∣ p * Nat.fib (k - 1) ^ (p - 1) * Nat.fib k) := by
    intro h
    have h1 : p ^ (v + 1) ∣ Nat.fib (k - 1) ^ (p - 1) * Nat.fib k := by
      have h' : p * p ^ (v + 1) ∣ p * (Nat.fib (k - 1) ^ (p - 1) * Nat.fib k) := by
        simpa [pow_succ', mul_assoc] using h
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp h'
    have hcop_pow : Nat.Coprime (p ^ (v + 1)) (Nat.fib (k - 1) ^ (p - 1)) :=
      ((hp.coprime_iff_not_dvd.mpr hcop).pow_left (v + 1)).pow_right (p - 1)
    exact hpv1_ndvd (hcop_pow.dvd_of_dvd_mul_left h1)
  have hdvd1 : p ^ (v + 1) ∣ Nat.fib (p * k) := by
    rw [hsplit]
    exact dvd_add hmain_dvd ((pow_dvd_pow p (by omega : v + 1 ≤ v + 2)).trans htail_dvd)
  have hndvd2 : ¬ (p ^ (v + 2) ∣ Nat.fib (p * k)) := by
    intro h
    rw [hsplit] at h
    exact hmain_ndvd ((Nat.dvd_add_left htail_dvd).mp h)
  have hfpk_ne : Nat.fib (p * k) ≠ 0 := (fib_pos_of_pos (p * k) (Nat.mul_pos hp.pos hk)).ne'
  apply le_antisymm
  · by_contra hgt
    have hge : v + 2 ≤ padicValNat p (Nat.fib (p * k)) := by omega
    exact hndvd2 ((pow_dvd_pow p hge).trans pow_padicValNat_dvd)
  · exact (padicValNat_dvd_iff_le hfpk_ne).mp hdvd1

private lemma padicValNat_fib_mul_two (k : ℕ) (hk : 1 ≤ k) (hdvd4 : 4 ∣ Nat.fib k) :
    padicValNat 2 (Nat.fib (2 * k)) = padicValNat 2 (Nat.fib k) + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfk_ne : Nat.fib k ≠ 0 := (fib_pos_of_pos k hk).ne'
  have h2_ndvd : ¬ (2 ∣ Nat.fib (k - 1)) := by
    intro h
    have hgcd : Nat.gcd (Nat.fib (k - 1)) (Nat.fib k) = 1 := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [← Nat.fib_coprime_fib_succ (k - 1)]
      rw [← this]
    have hd1 : 2 ∣ 1 := hgcd ▸ Nat.dvd_gcd h (dvd_trans (by decide : 2 ∣ 4) hdvd4)
    omega
  have hexp : Nat.fib (2 * k) = Nat.fib k * (2 * Nat.fib (k - 1) + Nat.fib k) := by
    have h := fib_mul_expansion 2 k hk
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.fib_zero, Nat.fib_one,
      Nat.fib_two, Nat.sub_self, Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, one_mul,
      mul_one, mul_zero] at h
    rw [h]; ring
  have hfac_ne : 2 * Nat.fib (k - 1) + Nat.fib k ≠ 0 := by omega
  have hfac_val : padicValNat 2 (2 * Nat.fib (k - 1) + Nat.fib k) = 1 := by
    have hd2 : 2 ∣ 2 * Nat.fib (k - 1) + Nat.fib k :=
      dvd_add (dvd_mul_right 2 _) (dvd_trans (by decide : 2 ∣ 4) hdvd4)
    have hnd4 : ¬ (4 ∣ 2 * Nat.fib (k - 1) + Nat.fib k) := by
      intro h4
      have h2m : 4 ∣ 2 * Nat.fib (k - 1) := (Nat.dvd_add_left hdvd4).mp h4
      rcases h2m with ⟨q, hq⟩
      exact h2_ndvd ⟨q, by omega⟩
    apply le_antisymm
    · by_contra hgt
      have hge : 2 ≤ padicValNat 2 (2 * Nat.fib (k - 1) + Nat.fib k) := by omega
      have h4 : 2 ^ 2 ∣ 2 * Nat.fib (k - 1) + Nat.fib k :=
        (pow_dvd_pow 2 hge).trans pow_padicValNat_dvd
      exact hnd4 (by simpa using h4)
    · exact one_le_padicValNat_of_dvd hfac_ne hd2
  rw [hexp, padicValNat.mul hfk_ne hfac_ne, hfac_val]

private lemma padicValNat_fib_odd_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (t : ℕ) :
    padicValNat p (Nat.fib (p ^ t * entryPoint p)) =
      padicValNat p (Nat.fib (entryPoint p)) + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have : Fact p.Prime := ⟨hp⟩
    have hzp_pos : 1 ≤ entryPoint p := (entryPoint_spec p hp.one_le).1
    have hpt_pos : 1 ≤ p ^ t * entryPoint p := Nat.mul_pos (pow_pos hp.pos t) hzp_pos
    have hdvd : p ∣ Nat.fib (p ^ t * entryPoint p) :=
      (dvd_fib_iff p (p ^ t * entryPoint p) hp.one_le).mpr (dvd_mul_left _ _)
    rw [pow_succ', mul_assoc, padicValNat_fib_mul_odd_prime p (p ^ t * entryPoint p) hp hp2 hpt_pos hdvd, ih]
    omega

private lemma entryPoint_odd_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) (he : 1 ≤ e) :
    entryPoint (p ^ e) =
      p ^ (e - padicValNat p (Nat.fib (entryPoint p))) * entryPoint p := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p (Nat.fib (entryPoint p))
  have hpe_pos : 1 ≤ p ^ e := pow_pos hp.pos e
  have hzp_pos : 1 ≤ entryPoint p := (entryPoint_spec p hp.one_le).1
  have hfz_ne : Nat.fib (entryPoint p) ≠ 0 := (fib_pos_of_pos _ hzp_pos).ne'
  have hs_pos : 1 ≤ s := one_le_padicValNat_of_dvd hfz_ne (entryPoint_spec p hp.one_le).2
  have hdvd_target : p ^ e ∣ Nat.fib (p ^ (e - s) * entryPoint p) := by
    have hval := padicValNat_fib_odd_prime_pow p hp hp2 (e - s)
    have hle : e ≤ padicValNat p (Nat.fib (p ^ (e - s) * entryPoint p)) := by omega
    exact (pow_dvd_pow p hle).trans pow_padicValNat_dvd
  have hdiv_upper : entryPoint (p ^ e) ∣ p ^ (e - s) * entryPoint p :=
    (dvd_fib_iff (p ^ e) _ hpe_pos).mp hdvd_target
  have hdiv_lower : entryPoint p ∣ entryPoint (p ^ e) := by
    have hp_dvd : p ∣ Nat.fib (entryPoint (p ^ e)) :=
      (dvd_pow_self p (by omega : e ≠ 0)).trans (entryPoint_spec (p ^ e) hpe_pos).2
    exact (dvd_fib_iff p _ hp.one_le).mp hp_dvd
  rcases hdiv_lower with ⟨q, hq⟩
  have hq_dvd : q ∣ p ^ (e - s) := by
    rw [hq, mul_comm (p ^ (e - s))] at hdiv_upper
    exact (mul_dvd_mul_iff_left (by omega : entryPoint p ≠ 0)).mp hdiv_upper
  obtain ⟨t, ht_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq_dvd
  have hval_t := padicValNat_fib_odd_prime_pow p hp hp2 t
  have hpe_dvd_t : p ^ e ∣ Nat.fib (p ^ t * entryPoint p) := by
    rw [mul_comm, ← hq]
    exact (entryPoint_spec (p ^ e) hpe_pos).2
  have hft_ne : Nat.fib (p ^ t * entryPoint p) ≠ 0 :=
    (fib_pos_of_pos _ (Nat.mul_pos (pow_pos hp.pos t) hzp_pos)).ne'
  have he_le : e ≤ s + t := by
    rw [← hval_t]
    exact (padicValNat_dvd_iff_le hft_ne).mp hpe_dvd_t
  have ht_eq : t = e - s := by omega
  rw [hq, ht_eq, mul_comm]

private lemma entryPoint_small :
    entryPoint 1 = 1 ∧ entryPoint 2 = 3 ∧ entryPoint 4 = 6 ∧ entryPoint 5 = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · exact Nat.le_of_dvd (by decide) ((dvd_fib_iff 1 1 (by decide)).mp (by decide))
    · exact (entryPoint_spec 1 (by decide)).1
  · apply le_antisymm
    · exact Nat.le_of_dvd (by decide) ((dvd_fib_iff 2 3 (by decide)).mp (by decide))
    · by_contra hlt
      have h1 := (entryPoint_spec 2 (by decide)).1
      have h2 := (entryPoint_spec 2 (by decide)).2
      interval_cases (entryPoint 2) <;> norm_num at h2
  · apply le_antisymm
    · exact Nat.le_of_dvd (by decide) ((dvd_fib_iff 4 6 (by decide)).mp (by decide))
    · by_contra hlt
      have h1 := (entryPoint_spec 4 (by decide)).1
      have h2 := (entryPoint_spec 4 (by decide)).2
      interval_cases (entryPoint 4) <;> norm_num at h2
  · apply le_antisymm
    · exact Nat.le_of_dvd (by decide) ((dvd_fib_iff 5 5 (by decide)).mp (by decide))
    · by_contra hlt
      have h1 := (entryPoint_spec 5 (by decide)).1
      have h2 := (entryPoint_spec 5 (by decide)).2
      interval_cases (entryPoint 5) <;> norm_num at h2

private lemma entryPoint_five_pow (e : ℕ) : entryPoint (5 ^ e) = 5 ^ e := by
  cases e with
  | zero => simpa using entryPoint_small.1
  | succ m =>
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h := entryPoint_odd_prime_pow 5 (by decide) (by decide) (m + 1) (by omega)
    have h5 : entryPoint 5 = 5 := entryPoint_small.2.2.2
    have hval : padicValNat 5 (Nat.fib (entryPoint 5)) = 1 := by
      rw [h5, show Nat.fib 5 = 5 by decide, padicValNat.self (by decide)]
    rw [h, hval, h5, Nat.add_sub_cancel, pow_succ]

private lemma padicValNat_fib_six_mul_two_pow (t : ℕ) :
    padicValNat 2 (Nat.fib (6 * 2 ^ t)) = 3 + t := by
  induction t with
  | zero =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [pow_zero, mul_one, show Nat.fib 6 = 2 ^ 3 by decide, padicValNat.prime_pow]
  | succ t ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hk_pos : 1 ≤ 6 * 2 ^ t := Nat.mul_pos (by decide) (pow_pos (by decide : 0 < 2) t)
    have hdvd4 : 4 ∣ Nat.fib (6 * 2 ^ t) := by
      have hle : 2 ≤ padicValNat 2 (Nat.fib (6 * 2 ^ t)) := by omega
      have h2 : 2 ^ 2 ∣ Nat.fib (6 * 2 ^ t) := (pow_dvd_pow 2 hle).trans pow_padicValNat_dvd
      simpa using h2
    rw [show 6 * 2 ^ (t + 1) = 2 * (6 * 2 ^ t) by ring,
      padicValNat_fib_mul_two (6 * 2 ^ t) hk_pos hdvd4, ih]
    omega

private lemma entryPoint_two_pow (e : ℕ) (he : 2 < e) :
    entryPoint (2 ^ e) = 3 * 2 ^ (e - 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2e_pos : 1 ≤ 2 ^ e := pow_pos (by decide : 0 < 2) e
  have htarget_eq : 3 * 2 ^ (e - 2) = 6 * 2 ^ (e - 3) := by
    have : e - 2 = (e - 3) + 1 := by omega
    rw [this, pow_succ']; ring
  have hdvd_target : 2 ^ e ∣ Nat.fib (6 * 2 ^ (e - 3)) := by
    have hval := padicValNat_fib_six_mul_two_pow (e - 3)
    have hle : e ≤ padicValNat 2 (Nat.fib (6 * 2 ^ (e - 3))) := by omega
    exact (pow_dvd_pow 2 hle).trans pow_padicValNat_dvd
  have hdiv_upper : entryPoint (2 ^ e) ∣ 6 * 2 ^ (e - 3) :=
    (dvd_fib_iff (2 ^ e) _ h2e_pos).mp hdvd_target
  have hdiv_lower : 6 ∣ entryPoint (2 ^ e) := by
    rw [← entryPoint_small.2.2.1]
    have h4_dvd : 4 ∣ Nat.fib (entryPoint (2 ^ e)) := by
      have h4e : 4 ∣ 2 ^ e := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact pow_dvd_pow 2 (by omega)
      exact h4e.trans (entryPoint_spec (2 ^ e) h2e_pos).2
    exact (dvd_fib_iff 4 _ (by decide)).mp h4_dvd
  rcases hdiv_lower with ⟨q, hq⟩
  have hq_dvd : q ∣ 2 ^ (e - 3) := by
    rw [hq] at hdiv_upper
    exact (mul_dvd_mul_iff_left (by decide : 6 ≠ 0)).mp hdiv_upper
  obtain ⟨t, ht_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq_dvd
  have hval_t := padicValNat_fib_six_mul_two_pow t
  have h2e_dvd_t : 2 ^ e ∣ Nat.fib (6 * 2 ^ t) := by
    rw [← hq]; exact (entryPoint_spec (2 ^ e) h2e_pos).2
  have hft_ne : Nat.fib (6 * 2 ^ t) ≠ 0 :=
    (fib_pos_of_pos _ (Nat.mul_pos (by decide) (pow_pos (by decide) t))).ne'
  have he_le : e ≤ 3 + t := by
    rw [← hval_t]; exact (padicValNat_dvd_iff_le hft_ne).mp h2e_dvd_t
  have ht_eq : t = e - 3 := by omega
  rw [hq, ht_eq, ← htarget_eq]

end A001177C2

theorem OMA.solution : type_of% @OMA.S_oeis_a001177_c2.main :=
  ⟨A001177C2.parent_main,
   A001177C2.dvd_fib_iff,
   A001177C2.entryPoint_mul_coprime,
   ⟨A001177C2.entryPoint_small.1, A001177C2.entryPoint_small.2.1,
    A001177C2.entryPoint_small.2.2.1, A001177C2.entryPoint_two_pow⟩,
   A001177C2.entryPoint_five_pow,
   fun p hp hp2 _ e he => A001177C2.entryPoint_odd_prime_pow p hp hp2 e he⟩
