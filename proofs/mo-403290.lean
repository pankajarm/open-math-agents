import OMAStatements.S_mo_403290

open Finset

namespace OMA.S_mo_403290

-- ============================================================================
-- Section 1: Part 1 — Uniform Coxeter Torus Mobius Inversion & Orbit Divisibility
-- ============================================================================

section Part1

private lemma coxeterFixedSet_card (M : ℕ) [NeZero M] (α : ℤ) (k : ℕ) :
    (coxeterFixedSet M α k).card = Nat.gcd (α ^ k - 1).natAbs M := by
  set c : ℤ := α ^ k - 1
  set g : ℕ := Nat.gcd c.natAbs M
  set M' : ℕ := M / g
  set c' : ℕ := c.natAbs / g
  have hMpos : 0 < M := NeZero.pos M
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hMpos
  have hgM : g ∣ M := Nat.gcd_dvd_right _ _
  have hgc : g ∣ c.natAbs := Nat.gcd_dvd_left _ _
  have hM_eq : g * M' = M := Nat.mul_div_cancel' hgM
  have hc_eq : g * c' = c.natAbs := Nat.mul_div_cancel' hgc
  have hcop : Nat.Coprime c' M' := Nat.coprime_div_gcd_div_gcd hgpos
  have hmem : ∀ x : ZMod M, x ∈ coxeterFixedSet M α k ↔ M' ∣ x.val := by
    intro x
    simp only [coxeterFixedSet, mem_filter, mem_univ, true_and]
    have h1 : ((α : ZMod M) ^ k - 1) * x = ((c * (x.val : ℤ) : ℤ) : ZMod M) := by
      simp [c]
    rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
    set v := x.val
    rw [← hM_eq, ← hc_eq, mul_assoc, Nat.mul_dvd_mul_iff_left hgpos]
    exact ⟨fun h => hcop.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h c'⟩
  have hbij : (coxeterFixedSet M α k).card = (Finset.univ : Finset (Fin g)).card := by
    refine Finset.card_bij (fun (x : ZMod M) _ => ⟨x.val / M', ?_⟩) ?_ ?_ ?_
    · have hx : x.val < M := x.val_lt
      have hM'pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hMpos hgM) hgpos
      exact (Nat.div_lt_iff_lt_mul hM'pos).mpr (by rw [hM_eq]; exact hx)
    · intro _ _; exact mem_univ _
    · intro x hx y hy hxy
      have hxd : M' ∣ x.val := (hmem x).mp hx
      have hyd : M' ∣ y.val := (hmem y).mp hy
      have hdiv : x.val / M' = y.val / M' := congrArg Fin.val hxy
      have hval : x.val = y.val := by
        rw [← Nat.div_mul_cancel hxd, ← Nat.div_mul_cancel hyd, hdiv]
      exact (ZMod.val_injective M) hval
    · intro i _
      have hi : i.val * M' < M := by
        rw [← hM_eq]
        exact Nat.mul_lt_mul_of_pos_right i.isLt (Nat.div_pos (Nat.le_of_dvd hMpos hgM) hgpos)
      refine ⟨((i.val * M' : ℕ) : ZMod M), ?_, ?_⟩
      · rw [hmem, ZMod.val_natCast_of_lt hi]
        exact dvd_mul_left M' i.val
      · ext
        dsimp only
        rw [ZMod.val_natCast_of_lt hi,
          Nat.mul_div_cancel i.val (Nat.div_pos (Nat.le_of_dvd hMpos hgM) hgpos)]
  rw [hbij, card_univ, Fintype.card_fin]

private lemma pow_mul_eq_self_of_dvd {M : ℕ} [NeZero M] {α : ℤ} {x : ZMod M} {d n : ℕ}
    (hd : (α : ZMod M) ^ d * x = x) (hdvd : d ∣ n) : (α : ZMod M) ^ n * x = x := by
  rcases hdvd with ⟨q, rfl⟩
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, mul_assoc, hd, ih]

private lemma period_spec {M : ℕ} [NeZero M] (α : ℤ) (h : ℕ) (hh : 1 ≤ h)
    (hα : (α : ZMod M) ^ h = 1) (x : ZMod M) :
    ∃ d : ℕ, 0 < d ∧ d ∣ h ∧ (∀ n : ℕ, ((α : ZMod M) ^ n - 1) * x = 0 ↔ d ∣ n) := by
  have hex : ∃ k : ℕ, 0 < k ∧ (α : ZMod M) ^ k * x = x :=
    ⟨h, hh, by rw [hα, one_mul]⟩
  classical
  let d := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_fix : (α : ZMod M) ^ d * x = x := (Nat.find_spec hex).2
  have hiff : ∀ n : ℕ, (α : ZMod M) ^ n * x = x ↔ d ∣ n := by
    intro n
    constructor
    · intro hn
      by_contra hnd
      have hrem_pos : 0 < n % d := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
      have hrem_lt : n % d < d := Nat.mod_lt n hd_pos
      have hrem_fix : (α : ZMod M) ^ (n % d) * x = x := by
        have hq : (α : ZMod M) ^ (d * (n / d)) * x = x :=
          pow_mul_eq_self_of_dvd hd_fix (dvd_mul_right d (n / d))
        have hsplit : n = n % d + d * (n / d) := by
          have := Nat.div_add_mod n d
          omega
        calc (α : ZMod M) ^ (n % d) * x
            = (α : ZMod M) ^ (n % d) * ((α : ZMod M) ^ (d * (n / d)) * x) := by rw [hq]
          _ = (α : ZMod M) ^ (n % d + d * (n / d)) * x := by rw [pow_add, mul_assoc]
          _ = (α : ZMod M) ^ n * x := by rw [← hsplit]
          _ = x := hn
      exact Nat.find_min hex hrem_lt ⟨hrem_pos, hrem_fix⟩
    · exact pow_mul_eq_self_of_dvd hd_fix
  refine ⟨d, hd_pos, (hiff h).mp (by rw [hα, one_mul]), fun n => ?_⟩
  rw [sub_mul, one_mul, sub_eq_zero]
  exact hiff n

private lemma coxeterRegularSet_card_mobius (M : ℕ) [NeZero M] (α : ℤ) (h : ℕ)
    (hh : 1 ≤ h) (hα : (α : ZMod M) ^ h = 1) :
    ((coxeterRegularSet M α h).card : ℤ) =
      ∑ d ∈ h.divisors,
        (ArithmeticFunction.moebius d : ℤ) * (Nat.gcd (α ^ (h / d) - 1).natAbs M : ℤ) := by
  have hterm : ∀ d ∈ h.divisors,
      (Nat.gcd (α ^ (h / d) - 1).natAbs M : ℤ) =
        ∑ x : ZMod M, if x ∈ coxeterFixedSet M α (h / d) then (1 : ℤ) else 0 := by
    intro d _
    rw [← coxeterFixedSet_card M α (h / d)]
    simp
  calc ((coxeterRegularSet M α h).card : ℤ)
      = ∑ x : ZMod M, if x ∈ coxeterRegularSet M α h then (1 : ℤ) else 0 := by
          simp
    _ = ∑ x : ZMod M, ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℤ) *
            if x ∈ coxeterFixedSet M α (h / d) then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        obtain ⟨dx, hdx_pos, hdx_dvd, hdx_iff⟩ := period_spec α h hh hα x
        have hreg : x ∈ coxeterRegularSet M α h ↔ dx = h := by
          simp only [coxeterRegularSet, mem_filter, mem_univ, true_and, mem_range]
          constructor
          · intro hx
            have hle : dx ≤ h := Nat.le_of_dvd hh hdx_dvd
            by_contra hne
            have hlt : dx < h := lt_of_le_of_ne hle hne
            exact hx dx hlt hdx_pos ((hdx_iff dx).mpr dvd_rfl)
          · rintro rfl k hk hk0 hfix
            have : dx ∣ k := (hdx_iff k).mp hfix
            exact absurd (Nat.le_of_dvd hk0 this) (not_le.mpr hk)
        have hfix_iff : ∀ d ∈ h.divisors,
            x ∈ coxeterFixedSet M α (h / d) ↔ d ∈ (h / dx).divisors := by
          intro d hd
          have hd_dvd : d ∣ h := Nat.dvd_of_mem_divisors hd
          have hq_pos : 0 < h / dx := Nat.div_pos (Nat.le_of_dvd hh hdx_dvd) hdx_pos
          simp only [coxeterFixedSet, mem_filter, mem_univ, true_and, Nat.mem_divisors]
          rw [hdx_iff (h / d)]
          refine ⟨fun h1 => ⟨?_, ne_of_gt hq_pos⟩, fun ⟨h1, _⟩ => ?_⟩
          · have hmul : dx * d ∣ h := by
              rcases h1 with ⟨c, hc⟩
              refine ⟨c, ?_⟩
              have := Nat.mul_div_cancel' hd_dvd
              nlinarith
            rcases hmul with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hmul2 : dx * (h / dx) = h := Nat.mul_div_cancel' hdx_dvd
            have : dx * (d * c) = dx * (h / dx) := by linarith
            exact (Nat.mul_left_cancel hdx_pos this).symm
          · rcases h1 with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hmul1 : d * (h / d) = h := Nat.mul_div_cancel' hd_dvd
            have hmul2 : dx * (h / dx) = h := Nat.mul_div_cancel' hdx_dvd
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hh
            have : d * (dx * c) = d * (h / d) := by
              calc d * (dx * c) = dx * (d * c) := by ring
                _ = dx * (h / dx) := by rw [← hc]
                _ = h := hmul2
                _ = d * (h / d) := hmul1.symm
            exact (Nat.mul_left_cancel hd_pos this).symm
        have hsub : (h / dx).divisors ⊆ h.divisors := by
          intro d hd
          rw [Nat.mem_divisors] at hd ⊢
          exact ⟨dvd_trans hd.1 (Nat.div_dvd_of_dvd hdx_dvd), ne_of_gt hh⟩
        have hsum : (∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℤ) *
            if x ∈ coxeterFixedSet M α (h / d) then (1 : ℤ) else 0) =
            ∑ d ∈ (h / dx).divisors, (ArithmeticFunction.moebius d : ℤ) := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun d hd => ?_
            rw [if_pos ((hfix_iff d (hsub hd)).mpr hd), mul_one]
          · intro d hd hnd
            rw [if_neg (fun hmem => hnd ((hfix_iff d hd).mp hmem)), mul_zero]
        rw [hsum]
        have hmob : ∑ d ∈ (h / dx).divisors, (ArithmeticFunction.moebius d : ℤ) =
            if h / dx = 1 then 1 else 0 := by
          have h1 := congrArg (fun f => f (h / dx)) ArithmeticFunction.moebius_mul_coe_zeta
          simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
          have hq_ne : h / dx ≠ 0 := ne_of_gt (Nat.div_pos (Nat.le_of_dvd hh hdx_dvd) hdx_pos)
          have hanti := Nat.sum_divisorsAntidiagonal
            (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))
            (n := h / dx)
          rw [hanti] at h1
          have hsum_eq : ∑ d ∈ (h / dx).divisors,
              (ArithmeticFunction.moebius d : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (h / dx / d)) =
              ∑ d ∈ (h / dx).divisors, (ArithmeticFunction.moebius d : ℤ) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_dvd : d ∣ h / dx := Nat.dvd_of_mem_divisors hd
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hq_ne)
            have hne : h / dx / d ≠ 0 := ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq_ne) hd_dvd) hd_pos)
            simp [ArithmeticFunction.zeta_apply, hne]
          rw [← hsum_eq]
          exact h1
        rw [hmob]
        have hdiv1 : h / dx = 1 ↔ dx = h := by
          constructor
          · intro h1
            have := Nat.mul_div_cancel' hdx_dvd
            rw [h1, mul_one] at this
            exact this
          · rintro rfl; exact Nat.div_self hh
        simp [hreg, hdiv1]
    _ = ∑ d ∈ h.divisors, ∑ x : ZMod M,
          (ArithmeticFunction.moebius d : ℤ) *
            if x ∈ coxeterFixedSet M α (h / d) then (1 : ℤ) else 0 := Finset.sum_comm
    _ = ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℤ) * (Nat.gcd (α ^ (h / d) - 1).natAbs M : ℤ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.mul_sum, ← hterm d hd]

private lemma coxeterRegularSet_card_dvd (M : ℕ) [NeZero M] (α : ℤ) (h : ℕ)
    (hh : 1 ≤ h) (hα : (α : ZMod M) ^ h = 1) :
    h ∣ (coxeterRegularSet M α h).card := by
  -- Action of Fin h on coxeterRegularSet M α h: every orbit has size h
  let orb : ZMod M → Finset (ZMod M) := fun x =>
    (Finset.range h).image (fun k => (α : ZMod M) ^ k * x)
  have horb_sub : ∀ x ∈ coxeterRegularSet M α h, orb x ⊆ coxeterRegularSet M α h := by
    intro x hx y hy
    simp only [orb, mem_image, mem_range] at hy
    rcases hy with ⟨k, hk, rfl⟩
    simp only [coxeterRegularSet, mem_filter, mem_univ, true_and, mem_range] at hx ⊢
    intro j hj hj0 hzero
    apply hx j hj hj0
    have hmul : (α : ZMod M) ^ (h - k) * (((α : ZMod M) ^ j - 1) * ((α : ZMod M) ^ k * x)) = 0 := by
      rw [hzero, mul_zero]
    have hpow : (α : ZMod M) ^ (h - k) * (α : ZMod M) ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk), hα]
    have hrearr : (α : ZMod M) ^ (h - k) * (((α : ZMod M) ^ j - 1) * ((α : ZMod M) ^ k * x)) =
        ((α : ZMod M) ^ j - 1) * x := by
      calc (α : ZMod M) ^ (h - k) * (((α : ZMod M) ^ j - 1) * ((α : ZMod M) ^ k * x))
          = ((α : ZMod M) ^ (h - k) * (α : ZMod M) ^ k) * (((α : ZMod M) ^ j - 1) * x) := by ring
        _ = ((α : ZMod M) ^ j - 1) * x := by rw [hpow, one_mul]
    rw [← hrearr]; exact hmul
  have horb_card : ∀ x ∈ coxeterRegularSet M α h, (orb x).card = h := by
    intro x hx
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [mem_coe, mem_range] at hi hj
    simp only [coxeterRegularSet, mem_filter, mem_univ, true_and, mem_range] at hx
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm hj hi (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hdiff_pos : 0 < j - i := Nat.sub_pos_of_lt hlt
    have hdiff_lt : j - i < h := by omega
    apply hx (j - i) hdiff_lt hdiff_pos
    rw [sub_mul, one_mul, sub_eq_zero]
    have hpow : (α : ZMod M) ^ (h - i) * (α : ZMod M) ^ i = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hi), hα]
    have hpow2 : (α : ZMod M) ^ (h - i) * (α : ZMod M) ^ j = (α : ZMod M) ^ (j - i) := by
      have : h - i + j = h + (j - i) := by omega
      rw [← pow_add, this, pow_add, hα, one_mul]
    dsimp only at hij
    calc (α : ZMod M) ^ (j - i) * x
        = (α : ZMod M) ^ (h - i) * ((α : ZMod M) ^ j * x) := by rw [← mul_assoc, hpow2]
      _ = (α : ZMod M) ^ (h - i) * ((α : ZMod M) ^ i * x) := by rw [hij]
      _ = x := by rw [← mul_assoc, hpow, one_mul]
  have horb_eq : ∀ x y, y ∈ orb x → orb y = orb x := by
    intro x y hy
    simp only [orb, mem_image, mem_range] at hy
    rcases hy with ⟨k, hk, rfl⟩
    ext z
    simp only [orb, mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(j + k) % h, Nat.mod_lt _ hh, ?_⟩
      have hdiv : j + k = h * ((j + k) / h) + (j + k) % h := (Nat.div_add_mod (j + k) h).symm
      rw [← mul_assoc, ← pow_add]
      conv_rhs => rw [hdiv, pow_add, pow_mul, hα, one_pow, one_mul]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(j + (h - k)) % h, Nat.mod_lt _ hh, ?_⟩
      have hmod : ((j + (h - k)) % h + k) % h = j := by
        rw [Nat.mod_add_mod]
        have : j + (h - k) + k = j + h := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have hdiv := (Nat.div_add_mod ((j + (h - k)) % h + k) h).symm
      rw [← mul_assoc, ← pow_add]
      conv_lhs => rw [hdiv, hmod, pow_add, pow_mul, hα, one_pow, one_mul]
  -- Partition coxeterRegularSet M α h by the map x ↦ orb x
  classical
  let orbs := (coxeterRegularSet M α h).image orb
  have hpart : (coxeterRegularSet M α h).card = ∑ O ∈ orbs, O.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := orb) (t := orbs) (fun x hx => mem_image_of_mem orb hx)]
    refine Finset.sum_congr rfl fun O hO => ?_
    rcases mem_image.mp hO with ⟨x, hx, rfl⟩
    congr 1
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨_, hy⟩
      rw [← hy]
      exact mem_image.mpr ⟨0, mem_range.mpr hh, by simp⟩
    · intro hy
      exact ⟨horb_sub x hx hy, horb_eq x y hy⟩
  rw [hpart]
  refine Finset.dvd_sum fun O hO => ?_
  rcases mem_image.mp hO with ⟨x, hx, rfl⟩
  rw [horb_card x hx]

end Part1

-- ============================================================================
-- Section 2: Elementary Divisibility & GCD Lemmas
-- ============================================================================

section NumberTheory

private lemma sum_moebius_divisors_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
  have h1 := congrArg (fun f => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  have hn1 : n ≠ 1 := by omega
  have hanti := Nat.sum_divisorsAntidiagonal
    (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))
    (n := n)
  rw [hanti] at h1
  have hsum_eq : ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d)) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hne : n / d ≠ 0 := ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos)
    simp [ArithmeticFunction.zeta_apply, hne]
  rw [← hsum_eq]
  simpa [hn1] using h1

private lemma sub_one_dvd_pow_sub_one (a m : ℕ) : a - 1 ∣ a ^ m - 1 := by
  cases a with
  | zero =>
    cases m with
    | zero => simp
    | succ m => simp
  | succ a =>
    induction m with
    | zero => simp
    | succ m ih =>
      have h : (a + 1) ^ (m + 1) - 1 = (a + 1) * ((a + 1) ^ m - 1) + a := by
        have h1 : 1 ≤ (a + 1) ^ m := Nat.one_le_pow m (a + 1) (Nat.succ_pos a)
        have h2 : 1 ≤ (a + 1) ^ (m + 1) := Nat.one_le_pow (m + 1) (a + 1) (Nat.succ_pos a)
        zify [h1, h2]; ring
      rw [Nat.succ_sub_one, h]
      exact dvd_add (dvd_mul_of_dvd_right (by simpa [Nat.succ_sub_one] using ih) _) dvd_rfl

private lemma pow_sub_one_dvd_pow_sub_one {q k n : ℕ} (h : k ∣ n) :
    q ^ k - 1 ∣ q ^ n - 1 := by
  rcases h with ⟨m, rfl⟩
  rw [pow_mul]
  exact sub_one_dvd_pow_sub_one (q ^ k) m

private lemma add_one_dvd_pow_add_one_of_odd (a m : ℕ) (hm : m % 2 = 1) :
    a + 1 ∣ a ^ m + 1 := by
  have h : ((a + 1 : ℕ) : ℤ) ∣ ((a ^ m + 1 : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have ha : (a : ZMod (a + 1)) = -1 := by
      have : ((a + 1 : ℕ) : ZMod (a + 1)) = 0 := ZMod.natCast_self (a + 1)
      push_cast at this
      exact eq_neg_of_add_eq_zero_left this
    rw [ha, Odd.neg_one_pow (Nat.odd_iff.mpr hm)]
    ring
  exact Int.ofNat_dvd.mp h

private lemma pow_add_one_dvd_pow_add_one {q k n : ℕ} (h : k ∣ n) (hodd : (n / k) % 2 = 1) :
    q ^ k + 1 ∣ q ^ n + 1 := by
  have hmul : k * (n / k) = n := Nat.mul_div_cancel' h
  rw [← hmul, pow_mul]
  exact add_one_dvd_pow_add_one_of_odd (q ^ k) (n / k) hodd

private lemma geom_sum_mul_sub_one (a m : ℕ) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.range m, a ^ i) * (a - 1) = a ^ m - 1 := by
  zify [ha, Nat.one_le_pow m a ha]
  have h := mul_geom_sum (a : ℤ) m
  linarith

private lemma gcd_pgl (q n k : ℕ) (hq : 2 ≤ q) (_hn : 1 ≤ n) (hk : k ∣ n) :
    Nat.gcd (q ^ k - 1) ((q ^ n - 1) / (q - 1)) =
      ((q ^ k - 1) / (q - 1)) * Nat.gcd (q - 1) (n / k) := by
  have hq1 : 1 ≤ q := by omega
  have hqsub : 0 < q - 1 := by omega
  set m := n / k
  have hkm : k * m = n := Nat.mul_div_cancel' hk
  set A := (q ^ k - 1) / (q - 1)
  have hA : q ^ k - 1 = (q - 1) * A := by
    rw [Nat.mul_div_cancel' (sub_one_dvd_pow_sub_one q k)]
  have hB : (q ^ n - 1) / (q - 1) = (∑ i ∈ Finset.range m, (q ^ k) ^ i) * A := by
    have hmul : (q ^ n - 1) = (∑ i ∈ Finset.range m, (q ^ k) ^ i) * (q ^ k - 1) := by
      rw [← hkm, pow_mul]
      exact (geom_sum_mul_sub_one (q ^ k) m (Nat.one_le_pow k q hq1)).symm
    rw [hmul, hA]
    have : (∑ i ∈ Finset.range m, (q ^ k) ^ i) * ((q - 1) * A) =
        (q - 1) * ((∑ i ∈ Finset.range m, (q ^ k) ^ i) * A) := by ring
    rw [this, Nat.mul_div_cancel_left _ hqsub]
  rw [hA, hB, Nat.gcd_mul_right, mul_comm]
  congr 1
  -- Show gcd (q - 1) (∑ i ∈ range m, (q ^ k) ^ i) = gcd (q - 1) m
  have hmod : (∑ i ∈ Finset.range m, (q ^ k) ^ i) ≡ m [MOD (q - 1)] := by
    have h1 : ∀ i, (q ^ k) ^ i ≡ 1 [MOD (q - 1)] := fun i => by
      have hqmod : q ≡ 1 [MOD (q - 1)] := by
        rw [Nat.modEq_iff_dvd]
        refine ⟨-1, ?_⟩
        zify [hq1]; ring
      simpa using (hqmod.pow k).pow i
    have hsum : (∑ i ∈ Finset.range m, (q ^ k) ^ i) ≡ ∑ _i ∈ Finset.range m, 1 [MOD (q - 1)] := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact ih.add (h1 m)
    simpa using hsum
  rw [Nat.gcd_comm (q - 1), Nat.gcd_comm (q - 1)]
  exact hmod.gcd_eq

private lemma gcd_sp (q n k : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : k ∣ 2 * n) :
    Nat.gcd (q ^ k - 1) (q ^ n + 1) =
      if k ∣ n then Nat.gcd (q - 1) 2 else q ^ (k / 2) + 1 := by
  have hq1 : 1 ≤ q := by omega
  split_ifs with hkn
  · -- k ∣ n: gcd(q^k - 1, q^n + 1) = gcd(q - 1, 2)
    have h1 : Nat.gcd (q ^ k - 1) (q ^ n + 1) ∣ Nat.gcd (q - 1) 2 := by
      have hdvd1 : Nat.gcd (q ^ k - 1) (q ^ n + 1) ∣ q ^ n - 1 :=
        dvd_trans (Nat.gcd_dvd_left _ _) (pow_sub_one_dvd_pow_sub_one hkn)
      have hdvd2 : Nat.gcd (q ^ k - 1) (q ^ n + 1) ∣ q ^ n + 1 := Nat.gcd_dvd_right _ _
      have hdvd_two : Nat.gcd (q ^ k - 1) (q ^ n + 1) ∣ 2 := by
        have hsub : (q ^ n + 1) - (q ^ n - 1) = 2 := by
          have := Nat.one_le_pow n q hq1; omega
        rw [← hsub]
        exact Nat.dvd_sub hdvd2 hdvd1
      -- If g ∣ 2, then g ∈ {1, 2}. If g = 2, then 2 ∣ q^n + 1, so q is odd, so 2 ∣ q - 1.
      have hle2 : Nat.gcd (q ^ k - 1) (q ^ n + 1) ≤ 2 := Nat.le_of_dvd (by omega) hdvd_two
      have hg_pos : 0 < Nat.gcd (q ^ k - 1) (q ^ n + 1) :=
        Nat.gcd_pos_of_pos_right _ (by positivity)
      have hcases : Nat.gcd (q ^ k - 1) (q ^ n + 1) = 1 ∨ Nat.gcd (q ^ k - 1) (q ^ n + 1) = 2 := by omega
      rcases hcases with hval | hval
      · rw [hval]; exact one_dvd _
      · rw [hval] at hdvd2 ⊢
        have hq_odd : q % 2 = 1 := by
          by_contra heven
          have hq2 : q % 2 = 0 := by omega
          have hqn : q ^ n % 2 = 0 := by
            rw [Nat.pow_mod, hq2, Nat.zero_pow (by omega)]
          have : (q ^ n + 1) % 2 = 1 := by omega
          have := Nat.mod_eq_zero_of_dvd hdvd2
          omega
        exact Nat.dvd_gcd (by omega) dvd_rfl
    have h2 : Nat.gcd (q - 1) 2 ∣ Nat.gcd (q ^ k - 1) (q ^ n + 1) := by
      refine Nat.dvd_gcd ?_ ?_
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (sub_one_dvd_pow_sub_one q k)
      · have hle2 : Nat.gcd (q - 1) 2 ≤ 2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
        have hg_pos : 0 < Nat.gcd (q - 1) 2 := Nat.gcd_pos_of_pos_right _ (by omega)
        have hcases : Nat.gcd (q - 1) 2 = 1 ∨ Nat.gcd (q - 1) 2 = 2 := by omega
        rcases hcases with hval | hval
        · rw [hval]; exact one_dvd _
        · have h2q : 2 ∣ q - 1 := hval ▸ Nat.gcd_dvd_left (q - 1) 2
          rw [hval]
          have hq_odd : q % 2 = 1 := by omega
          have hqn : q ^ n % 2 = 1 := by
            rw [Nat.pow_mod, hq_odd, one_pow]; rfl
          exact Nat.dvd_of_mod_eq_zero (by omega)
    exact Nat.dvd_antisymm h1 h2
  · -- ¬ k ∣ n: k = 2 * m, m ∣ n, n / m is odd
    rcases hk with ⟨t, ht⟩
    have ht_odd : t % 2 = 1 := by
      by_contra hteven
      have ht2 : 2 ∣ t := by omega
      rcases ht2 with ⟨u, rfl⟩
      apply hkn
      exact ⟨u, by linarith⟩
    have hk_even : 2 ∣ k :=
      (Nat.prime_two.dvd_mul.mp ⟨n, ht.symm⟩).resolve_right (by omega)
    set m := k / 2
    have hkm : k = 2 * m := (Nat.mul_div_cancel' hk_even).symm
    have hmt : n = m * t := by rw [hkm] at ht; linarith
    have hmn : m ∣ n := ⟨t, hmt⟩
    have hnm_odd : (n / m) % 2 = 1 := by
      have hm_pos : 0 < m := by
        by_contra hm0
        have : m = 0 := by omega
        rw [this, zero_mul] at hmt; omega
      rw [hmt, Nat.mul_div_cancel_left _ hm_pos]
      exact ht_odd
    have hdvd_left : q ^ m + 1 ∣ q ^ k - 1 := by
      have hfac : q ^ k - 1 = (q ^ m - 1) * (q ^ m + 1) := by
        rw [hkm, mul_comm 2 m, pow_mul]
        zify [Nat.one_le_pow m q hq1, Nat.one_le_pow 2 (q ^ m) (Nat.one_le_pow m q hq1)]
        ring
      rw [hfac]; exact dvd_mul_left _ _
    have hdvd_right : q ^ m + 1 ∣ q ^ n + 1 := pow_add_one_dvd_pow_add_one hmn hnm_odd
    have hge : q ^ m + 1 ∣ Nat.gcd (q ^ k - 1) (q ^ n + 1) := Nat.dvd_gcd hdvd_left hdvd_right
    -- Show the quotient g' = gcd / (q^m + 1) equals 1
    set g := Nat.gcd (q ^ k - 1) (q ^ n + 1)
    set g' := g / (q ^ m + 1)
    have hg_eq : (q ^ m + 1) * g' = g := Nat.mul_div_cancel' hge
    have hg'_dvd1 : g' ∣ q ^ m - 1 := by
      have hfac : q ^ k - 1 = (q ^ m + 1) * (q ^ m - 1) := by
        rw [hkm, mul_comm 2 m, pow_mul]
        zify [Nat.one_le_pow m q hq1, Nat.one_le_pow 2 (q ^ m) (Nat.one_le_pow m q hq1)]
        ring
      have h1 : (q ^ m + 1) * g' ∣ (q ^ m + 1) * (q ^ m - 1) := by
        rw [hg_eq, ← hfac]; exact Nat.gcd_dvd_left _ _
      exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h1
    have hg'_dvd2 : g' ∣ (q ^ n + 1) / (q ^ m + 1) := by
      have h1 : (q ^ m + 1) * g' ∣ (q ^ m + 1) * ((q ^ n + 1) / (q ^ m + 1)) := by
        rw [hg_eq, Nat.mul_div_cancel' hdvd_right]; exact Nat.gcd_dvd_right _ _
      exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h1
    -- In ZMod g', q^m = 1, so (q^n + 1)/(q^m + 1) ≡ ∑_{i<t} (-1)^i = 1 (mod g')
    -- Equivalently: (q^m + 1) * (q^n + 1)/(q^m + 1) = q^n + 1, and in ℤ,
    -- (q^n + 1)/(q^m + 1) = ∑ i ∈ range t, (-1)^i * (q^m)^i
    have hquot : (((q ^ n + 1) / (q ^ m + 1) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range t, (-1 : ℤ) ^ i * ((q ^ m : ℕ) : ℤ) ^ i := by
      have hmul : (((q ^ m + 1 : ℕ) : ℤ)) * (((q ^ n + 1) / (q ^ m + 1) : ℕ) : ℤ) =
          (((q ^ m + 1 : ℕ) : ℤ)) * ∑ i ∈ Finset.range t, (-1 : ℤ) ^ i * ((q ^ m : ℕ) : ℤ) ^ i := by
        have hl : (((q ^ m + 1 : ℕ) : ℤ)) * (((q ^ n + 1) / (q ^ m + 1) : ℕ) : ℤ) =
            ((q ^ n + 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd_right
        rw [hl]
        have hr : (((q ^ m + 1 : ℕ) : ℤ)) *
            ∑ i ∈ Finset.range t, (-1 : ℤ) ^ i * ((q ^ m : ℕ) : ℤ) ^ i =
            ((q ^ m : ℕ) : ℤ) ^ t + 1 := by
          have hsum := geom_sum_mul (-(q ^ m : ℤ)) t
          have heq : ∑ i ∈ Finset.range t, (-1 : ℤ) ^ i * ((q ^ m : ℕ) : ℤ) ^ i =
              ∑ i ∈ Finset.range t, (-(q ^ m : ℤ)) ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_pow]; simp
          rw [heq]
          have hodd_pow : (-(q ^ m : ℤ)) ^ t = -((q ^ m : ℤ) ^ t) :=
            Odd.neg_pow (Nat.odd_iff.mpr ht_odd) _
          push_cast
          nlinarith
        rw [hr, hmt, pow_mul]
        push_cast; rfl
      exact mul_left_cancel₀ (by positivity) hmul
    have hg'_dvd_one : g' ∣ 1 := by
      have h1 : (g' : ℤ) ∣ 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hqm : (q : ZMod g') ^ m = 1 := by
          have : (g' : ℤ) ∣ ((q ^ m : ℕ) : ℤ) - 1 := by
            have := Int.ofNat_dvd.mpr hg'_dvd1
            rwa [Nat.cast_sub (Nat.one_le_pow m q hq1), Nat.cast_one] at this
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ g').mpr this
          push_cast at hz
          exact sub_eq_zero.mp hz
        have hzero : ((((q ^ n + 1) / (q ^ m + 1) : ℕ) : ℤ) : ZMod g') = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ g').mpr (Int.ofNat_dvd.mpr hg'_dvd2)
        rw [hquot] at hzero
        push_cast at hzero
        have hsimp : ∑ i ∈ Finset.range t, (-1 : ZMod g') ^ i * ((q : ZMod g') ^ m) ^ i = 1 := by
          simp_rw [hqm, one_pow, mul_one]
          have : ∀ k : ℕ, ∑ i ∈ Finset.range (2 * k + 1), (-1 : ZMod g') ^ i = 1 := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
                Finset.sum_range_succ, Finset.sum_range_succ, ih]
              have h1 : (-1 : ZMod g') ^ (2 * k + 1) = -1 := by
                rw [pow_succ, pow_mul]; simp
              have h2 : (-1 : ZMod g') ^ (2 * k + 1 + 1) = 1 := by
                rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; simp
              rw [h1, h2]; ring
          have ht_eq : t = 2 * (t / 2) + 1 := by omega
          rw [ht_eq]
          exact this (t / 2)
        rw [hsimp] at hzero
        simpa using hzero
      exact Int.ofNat_dvd.mp h1
    have hg'_eq : g' = 1 := Nat.dvd_one.mp hg'_dvd_one
    rw [← hg_eq, hg'_eq, mul_one]

private lemma int_pow_sub_one_natAbs (q k : ℕ) (hq : 1 ≤ q) :
    ((q : ℤ) ^ k - 1).natAbs = q ^ k - 1 := by
  have h : (q : ℤ) ^ k - 1 = ((q ^ k - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow k q hq), Nat.cast_pow, Nat.cast_one]
  rw [h, Int.natAbs_natCast]

end NumberTheory

-- ============================================================================
-- Section 3: Main Theorem Assembly
-- ============================================================================

end OMA.S_mo_403290

theorem OMA.solution : type_of% @OMA.S_mo_403290.main := by
  open OMA.S_mo_403290 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Uniform Coxeter Torus
    intro M _ α h hh hα
    exact ⟨coxeterFixedSet_card M α,
           coxeterRegularSet_card_mobius M α h hh hα,
           coxeterRegularSet_card_dvd M α h hh hα⟩
  · -- Part 2: GL_n(F_q)
    intro q n hq hn _
    have hq1 : 1 ≤ q := by omega
    have hα : ((q : ℤ) : ZMod (q ^ n - 1)) ^ n = 1 := by
      have h : ((q ^ n - 1 : ℕ) : ℤ) ∣ (q : ℤ) ^ n - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow n q hq1), Nat.cast_pow, Nat.cast_one]
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ n - 1)).mpr h
      simpa using sub_eq_zero.mp (by simpa using hz)
    rw [coxeterRegularSet_card_mobius (q ^ n - 1) (q : ℤ) n (by omega) hα]
    have hterm : ∀ d ∈ n.divisors,
        (Nat.gcd ((q : ℤ) ^ (n / d) - 1).natAbs (q ^ n - 1) : ℤ) =
          (q ^ (n / d) : ℤ) - 1 := by
      intro d hd
      have hle : 1 ≤ q ^ (n / d) := Nat.one_le_pow (n / d) q hq1
      rw [int_pow_sub_one_natAbs q (n / d) hq1,
        Nat.gcd_eq_left (pow_sub_one_dvd_pow_sub_one (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))),
        Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    calc ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
            (Nat.gcd ((q : ℤ) ^ (n / d) - 1).natAbs (q ^ n - 1) : ℤ)
        = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * ((q ^ (n / d) : ℤ) - 1) :=
          Finset.sum_congr rfl fun d hd => by rw [hterm d hd]
      _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (q ^ (n / d) : ℤ) -
          ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = irredPolyCountNum q n := by
          rw [sum_moebius_divisors_eq_zero hn, sub_zero]; rfl
  · -- Part 3: PGL_n(F_q)
    intro q n hq hn
    refine ⟨fun k hk => gcd_pgl q n k hq hn hk, ?_⟩
    intro _
    have hq1 : 1 ≤ q := by omega
    have hα : ((q : ℤ) : ZMod ((q ^ n - 1) / (q - 1))) ^ n = 1 := by
      have hdvd : (q ^ n - 1) / (q - 1) ∣ q ^ n - 1 :=
        Nat.div_dvd_of_dvd (sub_one_dvd_pow_sub_one q n)
      have h : (((q ^ n - 1) / (q - 1) : ℕ) : ℤ) ∣ (q : ℤ) ^ n - 1 := by
        have := Int.ofNat_dvd.mpr hdvd
        rwa [Nat.cast_sub (Nat.one_le_pow n q hq1), Nat.cast_pow, Nat.cast_one] at this
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ((q ^ n - 1) / (q - 1))).mpr h
      simpa using sub_eq_zero.mp (by simpa using hz)
    rw [coxeterRegularSet_card_mobius _ (q : ℤ) n hn hα]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    rw [int_pow_sub_one_natAbs q (n / d) hq1,
      gcd_pgl q n (n / d) hq hn (Nat.div_dvd_of_dvd hd_dvd),
      Nat.div_div_self hd_dvd (by omega)]
  · -- Part 3b: PGL_2(F_q) specialization
    intro q hq _
    have hq1 : 1 ≤ q := by omega
    have hM : (q ^ 2 - 1) / (q - 1) = q + 1 := by
      have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
        zify [hq1, Nat.one_le_pow 2 q hq1]; ring
      rw [hfac, Nat.mul_div_cancel_left _ (by omega)]
    have hα : ((q : ℤ) : ZMod ((q ^ 2 - 1) / (q - 1))) ^ 2 = 1 := by
      have hdvd : (q ^ 2 - 1) / (q - 1) ∣ q ^ 2 - 1 :=
        Nat.div_dvd_of_dvd (sub_one_dvd_pow_sub_one q 2)
      have h : (((q ^ 2 - 1) / (q - 1) : ℕ) : ℤ) ∣ (q : ℤ) ^ 2 - 1 := by
        have := Int.ofNat_dvd.mpr hdvd
        rwa [Nat.cast_sub (Nat.one_le_pow 2 q hq1), Nat.cast_pow, Nat.cast_one] at this
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ((q ^ 2 - 1) / (q - 1))).mpr h
      simpa using sub_eq_zero.mp (by simpa using hz)
    have hcard_int := coxeterRegularSet_card_mobius ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2 (by omega) hα
    have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hdiv2, Finset.sum_pair (by decide)] at hcard_int
    have hmu1 : (ArithmeticFunction.moebius 1 : ℤ) = 1 := by simp
    have hmu2 : (ArithmeticFunction.moebius 2 : ℤ) = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    rw [hmu1, hmu2] at hcard_int
    have hg1 : Nat.gcd ((q : ℤ) ^ 2 - 1).natAbs ((q ^ 2 - 1) / (q - 1)) = q + 1 := by
      rw [int_pow_sub_one_natAbs q 2 hq1, hM, Nat.gcd_eq_right]
      have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
        zify [hq1, Nat.one_le_pow 2 q hq1]; ring
      rw [hfac]; exact dvd_mul_right _ _
    have hg2 : Nat.gcd ((q : ℤ) ^ 1 - 1).natAbs ((q ^ 2 - 1) / (q - 1)) = Nat.gcd (q - 1) 2 := by
      rw [int_pow_sub_one_natAbs q 1 hq1, pow_one, hM]
      have : q + 1 = 2 + (q - 1) := by omega
      rw [this, Nat.gcd_add_self_right]
    simp only [Nat.div_one, Nat.div_self (by omega : 0 < 2)] at hcard_int
    rw [hg1, hg2] at hcard_int
    split_ifs with hqeven
    · have hgcd : Nat.gcd (q - 1) 2 = 1 := by
        have hodd : (q - 1) % 2 = 1 := by omega
        have : Nat.gcd (q - 1) 2 ∣ 2 := Nat.gcd_dvd_right _ _
        have hle : Nat.gcd (q - 1) 2 ≤ 2 := Nat.le_of_dvd (by omega) this
        have hpos : 0 < Nat.gcd (q - 1) 2 := Nat.gcd_pos_of_pos_right _ (by omega)
        have hcases : Nat.gcd (q - 1) 2 = 1 ∨ Nat.gcd (q - 1) 2 = 2 := by omega
        rcases hcases with hv | hv
        · exact hv
        · have : 2 ∣ q - 1 := hv ▸ Nat.gcd_dvd_left _ _
          omega
      rw [hgcd] at hcard_int
      have hcard : (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card = q := by omega
      rw [hcard]
    · have hgcd : Nat.gcd (q - 1) 2 = 2 := by
        have hev : 2 ∣ q - 1 := by omega
        exact Nat.gcd_eq_right hev
      rw [hgcd] at hcard_int
      have hcard : (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card = q - 1 := by omega
      rw [hcard]
  · -- Part 4: U_n(F_q) for odd n >= 3
    intro q n hq hn hodd _
    have hα : (((-(q : ℤ) : ℤ) : ZMod (q ^ n + 1))) ^ n = 1 := by
      have h : ((q ^ n + 1 : ℕ) : ℤ) ∣ (-(q : ℤ)) ^ n - 1 := by
        rw [Odd.neg_pow (Nat.odd_iff.mpr hodd)]
        refine ⟨-1, ?_⟩
        push_cast; ring
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ n + 1)).mpr h
      simpa using sub_eq_zero.mp (by simpa using hz)
    rw [coxeterRegularSet_card_mobius (q ^ n + 1) (-(q : ℤ)) n (by omega) hα]
    have hterm : ∀ d ∈ n.divisors,
        (Nat.gcd ((-(q : ℤ)) ^ (n / d) - 1).natAbs (q ^ n + 1) : ℤ) =
          (q ^ (n / d) : ℤ) + 1 := by
      intro d hd
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hnd_odd : (n / d) % 2 = 1 := by
        by_contra hev
        have h2 : 2 ∣ n / d := by omega
        have : 2 ∣ n := hmul ▸ dvd_mul_of_dvd_right h2 d
        omega
      have hd_odd : d % 2 = 1 := by
        by_contra hev
        have h2 : 2 ∣ d := by omega
        have : 2 ∣ n := hmul ▸ dvd_mul_of_dvd_left h2 (n / d)
        omega
      have hnat : ((-(q : ℤ)) ^ (n / d) - 1).natAbs = q ^ (n / d) + 1 := by
        rw [Odd.neg_pow (Nat.odd_iff.mpr hnd_odd)]
        have : -((q : ℤ) ^ (n / d)) - 1 = -((q ^ (n / d) + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_neg, Int.natAbs_natCast]
      rw [hnat]
      have hdvd : q ^ (n / d) + 1 ∣ q ^ n + 1 := by
        refine pow_add_one_dvd_pow_add_one (Nat.div_dvd_of_dvd hd_dvd) ?_
        rw [Nat.div_div_self hd_dvd (by omega)]
        exact hd_odd
      rw [Nat.gcd_eq_left hdvd]
      push_cast; rfl
    calc ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
            (Nat.gcd ((-(q : ℤ)) ^ (n / d) - 1).natAbs (q ^ n + 1) : ℤ)
        = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * ((q ^ (n / d) : ℤ) + 1) :=
          Finset.sum_congr rfl fun d hd => by rw [hterm d hd]
      _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (q ^ (n / d) : ℤ) +
          ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      _ = irredPolyCountNum q n := by
          rw [sum_moebius_divisors_eq_zero (by omega), add_zero]; rfl
  · -- Part 5: Sp_{2n}(F_q) / SO_{2n+1}(F_q)
    intro q n hq hn
    refine ⟨fun k hk => gcd_sp q n k hq hn hk, ?_⟩
    intro _
    have hq1 : 1 ≤ q := by omega
    have hα : ((q : ℤ) : ZMod (q ^ n + 1)) ^ (2 * n) = 1 := by
      have h : ((q ^ n + 1 : ℕ) : ℤ) ∣ (q : ℤ) ^ (2 * n) - 1 := by
        refine ⟨(q : ℤ) ^ n - 1, ?_⟩
        rw [mul_comm 2 n, pow_mul]
        push_cast; ring
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ n + 1)).mpr h
      simpa using sub_eq_zero.mp (by simpa using hz)
    rw [coxeterRegularSet_card_mobius (q ^ n + 1) (q : ℤ) (2 * n) (by omega) hα]
    -- Split (2 * n).divisors into odd and even divisors
    rw [← Finset.sum_filter_add_sum_filter_not (2 * n).divisors (fun d => d % 2 = 1)]
    congr 1
    · -- Odd divisors of 2 * n = odd divisors of n
      have hfilt : (2 * n).divisors.filter (fun d => d % 2 = 1) =
          n.divisors.filter (fun d => d % 2 = 1) := by
        ext d
        simp only [mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd, _⟩, hodd⟩
          have hcop : Nat.Coprime d 2 := by
            rw [Nat.coprime_comm]
            exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          exact ⟨⟨(hcop.dvd_mul_left).mp hd, by omega⟩, hodd⟩
        · rintro ⟨⟨hd, _⟩, hodd⟩
          exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, hodd⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [mem_filter, Nat.mem_divisors] at hd
      rw [int_pow_sub_one_natAbs q (2 * n / d) hq1,
        gcd_sp q n (2 * n / d) hq hn (Nat.div_dvd_of_dvd (dvd_mul_of_dvd_right hd.1.1 2))]
      have hdiv_eq : 2 * n / d = 2 * (n / d) := Nat.mul_div_assoc 2 hd.1.1
      have hndvd : ¬ (2 * n / d ∣ n) := by
        rw [hdiv_eq]
        intro ⟨c, hc⟩
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1.1
        have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd.1.1) (Nat.pos_of_dvd_of_pos hd.1.1 hn)
        have : d = 2 * c := by
          have : (n / d) * d = (n / d) * (2 * c) := by linarith
          exact Nat.mul_left_cancel hnd_pos this
        omega
      rw [if_neg hndvd, hdiv_eq, Nat.mul_div_cancel_left _ (by omega)]
    · -- Even divisors of 2 * n are {2 * e | e ∈ n.divisors}
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [mem_filter, Nat.mem_divisors] at hd ⊢
        have h2d : 2 ∣ d := by omega
        rcases h2d with ⟨e, rfl⟩
        rw [Nat.mul_div_cancel_left _ (by omega)]
        exact ⟨(Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hd.1.1, by omega⟩
      · intro d₁ hd₁ d₂ hd₂ h
        simp only [mem_filter] at hd₁ hd₂
        omega
      · intro e he
        simp only [Nat.mem_divisors] at he
        refine ⟨2 * e, ?_, Nat.mul_div_cancel_left _ (by omega)⟩
        simp only [mem_filter, Nat.mem_divisors]
        exact ⟨⟨Nat.mul_dvd_mul_left 2 he.1, by omega⟩, by omega⟩
      · intro d hd
        simp only [mem_filter, Nat.mem_divisors] at hd
        have h2d : 2 ∣ d := by omega
        have hd_eq : 2 * (d / 2) = d := Nat.mul_div_cancel' h2d
        rw [int_pow_sub_one_natAbs q (2 * n / d) hq1,
          gcd_sp q n (2 * n / d) hq hn (Nat.div_dvd_of_dvd hd.1.1)]
        have hdvd_n : 2 * n / d ∣ n := by
          rw [← hd_eq, Nat.mul_div_mul_left _ _ (by omega : 0 < 2)]
          have : d / 2 ∣ n := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp (hd_eq.symm ▸ hd.1.1)
          exact Nat.div_dvd_of_dvd this
        rw [if_pos hdvd_n, hd_eq, mul_comm]
