import OMAStatements.S_mo_512891
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

namespace OMA_mo_512891

open OMA.S_mo_512891

-- Part 1: Universal Frobenius trace congruence Tr(A^p) ≡ Tr(A) (mod p)
private lemma nat_prime_of_isPrimeNat {p : Nat} (hp : IsPrimeNat p) : Nat.Prime p :=
  Nat.prime_def.mpr hp

private lemma finSum_eq_sum (n : Nat) (f : Fin n → Int) :
    finSum n f = ∑ i : Fin n, f i := by
  unfold finSum
  have hgo : ∀ (k : Nat) (hk : k ≤ n),
      finSum.go n f k hk = ∑ i : Fin k, f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simp [finSum.go]
    | succ m ih =>
      intro hk
      simp only [finSum.go, Fin.sum_univ_castSucc]
      rw [ih (Nat.le_of_succ_le hk)]
      rfl
  exact hgo n (Nat.le_refl n)

private lemma matPow_succ_eq_sum {d : Nat} (A : Fin d → Fin d → Int) :
    ∀ (k : Nat) (i j : Fin d),
      matPow A (k + 1) i j =
        ∑ f : Fin (k + 1) → Fin d,
          if f 0 = i then
            (∏ t : Fin k, A (f t.castSucc) (f t.succ)) * A (f (Fin.last k)) j
          else 0 := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [matPow, matMul, matId, finSum_eq_sum, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have h1 : (∑ x : Fin d, (if i = x then (1 : Int) else 0) * A x j) = A i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    rw [Finset.sum_eq_single (fun _ : Fin 1 => i)]
    · simp
    · intro f _ hf
      have hne : f 0 ≠ i := by intro h0; apply hf; funext x; fin_cases x; exact h0
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    intro i j
    have hmul : matPow A (m + 2) i j = ∑ x : Fin d, matPow A (m + 1) i x * A x j := by
      rw [matPow, matMul, finSum_eq_sum]
    rw [hmul]
    have hstep : ∀ x : Fin d, matPow A (m + 1) i x * A x j =
        ∑ f : Fin (m + 1) → Fin d,
          if f 0 = i then
            ((∏ t : Fin m, A (f t.castSucc) (f t.succ)) * A (f (Fin.last m)) x) * A x j
          else 0 := by
      intro x
      rw [ih i x, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      split_ifs
      · rfl
      · exact zero_mul _
    rw [Finset.sum_congr rfl (fun x _ => hstep x)]
    rw [Finset.sum_comm]
    let e : (Fin (m + 2) → Fin d) ≃ (Fin (m + 1) → Fin d) × Fin d :=
      { toFun := fun g => (fun t => g t.castSucc, g (Fin.last (m + 1)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun g => by
          funext t
          refine Fin.lastCases ?_ (fun s => ?_) t
          · exact Fin.snoc_last _ _
          · exact Fin.snoc_castSucc _ _ _
        right_inv := fun ⟨f, x⟩ => by
          apply Prod.ext
          · funext s; dsimp only; exact Fin.snoc_castSucc _ _ _
          · dsimp only; exact Fin.snoc_last _ _ }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e]
    intro g
    dsimp [e]
    by_cases h0 : g 0 = i
    · simp only [h0, ↓reduceIte]
      rw [Fin.prod_univ_castSucc]
      rfl
    · simp only [h0, ↓reduceIte]

private lemma matTrace_pow_eq_zmod_sum {d p : Nat} [Fact p.Prime] (A : Fin d → Fin d → Int) :
    ((matTrace (matPow A p) : Int) : ZMod p) =
      ∑ f : ZMod p → Fin d, ∏ t : ZMod p, (A (f t) (f (t + 1)) : ZMod p) := by
  have hp : p ≥ 1 := Nat.Prime.one_le Fact.out
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have htr : matTrace (matPow A (k + 1)) =
      ∑ f : Fin (k + 1) → Fin d,
        (∏ t : Fin k, A (f t.castSucc) (f t.succ)) * A (f (Fin.last k)) (f 0) := by
    simp only [matTrace, finSum_eq_sum]
    simp_rw [matPow_succ_eq_sum A k]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [Finset.sum_eq_single (f 0)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr, Int.cast_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Int.cast_mul, Int.cast_prod]
  change (∏ t : Fin k, (A (f t.castSucc) (f t.succ) : ZMod (k + 1))) *
      (A (f (Fin.last k)) (f 0) : ZMod (k + 1)) =
      ∏ t : Fin (k + 1), (A (f t) (f ((t : ZMod (k + 1)) + 1)) : ZMod (k + 1))
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl (fun t _ => ?_)
    have hsucc : (t.castSucc : ZMod (k + 1)) + 1 = t.succ := by
      apply Fin.ext
      change (t.val + (1 : ZMod (k + 1)).val) % (k + 1) = t.val + 1
      have h1 : (1 : ZMod (k + 1)).val = 1 := by
        have hlt : 1 < k + 1 := Nat.Prime.one_lt Fact.out
        exact ZMod.val_one (k + 1)
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [hsucc]
  · have hlast : (Fin.last k : ZMod (k + 1)) + 1 = 0 := by
      apply Fin.ext
      change (k + (1 : ZMod (k + 1)).val) % (k + 1) = 0
      have h1 : (1 : ZMod (k + 1)).val = 1 := ZMod.val_one (k + 1)
      rw [h1, Nat.mod_self]
    rw [hlast]

private lemma part1 (d p : Nat) (A : Fin d → Fin d → Int) (hp : IsPrimeNat p) :
    (p : Int) ∣ (matTrace (matPow A p) - matTrace A) := by
  haveI : Fact p.Prime := ⟨nat_prime_of_isPrimeNat hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  rw [matTrace_pow_eq_zmod_sum]
  -- Split ZMod p → Fin d into constant and non-constant functions
  let W : (ZMod p → Fin d) → ZMod p := fun f => ∏ t : ZMod p, (A (f t) (f (t + 1)) : ZMod p)
  let isConst : (ZMod p → Fin d) → Prop := fun f => ∀ t : ZMod p, f t = f 0
  haveI : DecidablePred isConst := fun _ => inferInstance
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isConst W]
  -- 1. Constant functions sum to matTrace A (mod p) via Fermat's Little Theorem
  have hconst : ∑ f ∈ Finset.univ.filter isConst, W f = ((matTrace A : Int) : ZMod p) := by
    simp only [matTrace, finSum_eq_sum, Int.cast_sum]
    refine Finset.sum_bij (fun f _ => f 0) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f1 hf1 f2 hf2 heq
      rw [Finset.mem_filter] at hf1 hf2
      funext t
      rw [hf1.2 t, hf2.2 t, heq]
    · intro j _
      refine ⟨fun _ => j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩
    · intro f hf
      rw [Finset.mem_filter] at hf
      dsimp only [W]
      have hprod : (∏ t : ZMod p, (A (f t) (f (t + 1)) : ZMod p)) = (A (f 0) (f 0) : ZMod p) ^ p := by
        calc (∏ t : ZMod p, (A (f t) (f (t + 1)) : ZMod p))
            = ∏ _t : ZMod p, (A (f 0) (f 0) : ZMod p) :=
                Finset.prod_congr rfl (fun t _ => by rw [hf.2 t, hf.2 (t + 1)])
          _ = (A (f 0) (f 0) : ZMod p) ^ p := by simp [ZMod.card]
      rw [hprod, ZMod.pow_card]
  -- 2. Non-constant functions sum to 0 (mod p) via cyclic shift orbits of size p
  have hnonconst : ∑ f ∈ Finset.univ.filter (fun f => ¬ isConst f), W f = 0 := by
    let shift : ZMod p → (ZMod p → Fin d) → (ZMod p → Fin d) := fun k f t => f (t + k)
    let orb : (ZMod p → Fin d) → Finset (ZMod p → Fin d) := fun f => Finset.univ.image (fun k => shift k f)
    have hW_shift : ∀ k f, W (shift k f) = W f := by
      intro k f
      dsimp only [W, shift]
      refine Fintype.prod_equiv (Equiv.addRight k) _ _ (fun t => ?_)
      simp [add_right_comm]
    have horb_sum : ∀ f, ¬ isConst f → ∑ g ∈ orb f, W g = 0 := by
      intro f hf
      have hinj : Function.Injective (fun k : ZMod p => shift k f) := by
        intro k1 k2 heq
        by_contra hne
        apply hf
        have hdiff : k2 - k1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have hstep : ∀ t : ZMod p, f (t + (k2 - k1)) = f t := fun t => by
          have := congrFun heq (t - k1)
          dsimp [shift] at this
          have h1 : t - k1 + k1 = t := sub_add_cancel t k1
          have h2 : t - k1 + k2 = t + (k2 - k1) := by ring
          rw [h1, h2] at this
          exact this.symm
        have hmul : ∀ (n : Nat) (t : ZMod p), f (t + (n : ZMod p) * (k2 - k1)) = f t := by
          intro n
          induction n with
          | zero => intro t; simp
          | succ m ih =>
            intro t
            rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hstep, ih]
        intro t
        let u : ZMod p := t * (k2 - k1)⁻¹
        have hu : (u.val : ZMod p) * (k2 - k1) = t := by
          rw [ZMod.natCast_zmod_val]
          dsimp only [u]
          rw [mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
        have := hmul u.val 0
        rw [zero_add, hu] at this
        exact this
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      calc ∑ k : ZMod p, W (shift k f)
          = ∑ _k : ZMod p, W f := Finset.sum_congr rfl (fun k _ => hW_shift k f)
        _ = (p : ZMod p) * W f := by simp [ZMod.card]
        _ = 0 := by simp
    -- Partition non-constant functions by their orbits using strong induction on Finset.card
    have hsum_gen : ∀ (S : Finset (ZMod p → Fin d)),
        (∀ f ∈ S, ¬ isConst f) →
        (∀ f ∈ S, ∀ k : ZMod p, shift k f ∈ S) →
        ∑ f ∈ S, W f = 0 := by
      intro S
      induction hn : S.card using Nat.strong_induction_on generalizing S with
      | _ n ih =>
        intro hnc hclosed
        by_cases hne : S.Nonempty
        · obtain ⟨f0, hf0⟩ := hne
          have hsub : orb f0 ⊆ S := by
            intro g hg
            rw [Finset.mem_image] at hg
            obtain ⟨k, _, rfl⟩ := hg
            exact hclosed f0 hf0 k
          rw [← Finset.sum_sdiff hsub, horb_sum f0 (hnc f0 hf0), add_zero]
          have hcard : (S \ orb f0).card < n := by
            rw [← hn]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
            have hmem : f0 ∈ orb f0 := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by funext t; simp [shift]⟩
            have : f0 ∈ S \ orb f0 := heq.symm ▸ hf0
            exact (Finset.mem_sdiff.mp this).2 hmem
          apply ih (S \ orb f0).card hcard (S \ orb f0) rfl
          · intro g hg; exact hnc g (Finset.mem_sdiff.mp hg).1
          · intro g hg k
            rw [Finset.mem_sdiff] at hg ⊢
            refine ⟨hclosed g hg.1 k, fun hmem => hg.2 ?_⟩
            rw [Finset.mem_image] at hmem ⊢
            obtain ⟨k', _, hk'⟩ := hmem
            refine ⟨k' - k, Finset.mem_univ _, ?_⟩
            funext t
            have := congrFun hk' (t - k)
            dsimp [shift] at this ⊢
            rw [sub_add_cancel] at this
            have harg : t - k + k' = t + (k' - k) := by ring
            rw [harg] at this
            exact this
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    apply hsum_gen
    · intro f hf; exact (Finset.mem_filter.mp hf).2
    · intro f hf k
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, fun hc => hf.2 (fun t => ?_)⟩
      have h1 := hc (t - k)
      have h2 := hc (-k)
      dsimp [shift] at h1 h2
      rw [sub_add_cancel] at h1
      rw [neg_add_cancel] at h2
      rw [h1, ← h2]
  rw [hconst, hnonconst, add_zero]

-- Part 2: Universal non-Archimedean Newton polygon theorem
private lemma valLe_refl (x : Option Nat) : valLe x x := by
  cases x <;> simp [valLe]

private lemma valLe_trans {x y z : Option Nat} (h1 : valLe x y) (h2 : valLe y z) : valLe x z := by
  cases x <;> cases y <;> cases z <;> simp [valLe] at h1 h2 ⊢ <;> omega

private lemma valAdd_comm (x y : Option Nat) : valAdd x y = valAdd y x := by
  cases x <;> cases y <;> simp [valAdd, Nat.add_comm]

private lemma valAdd_mono {x1 x2 y1 y2 : Option Nat} (hx : valLe x1 x2) (hy : valLe y1 y2) :
    valLe (valAdd x1 y1) (valAdd x2 y2) := by
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp [valLe, valAdd] at hx hy ⊢ <;> omega

private lemma valLt_of_valLt_valLe {x y z : Option Nat} (h1 : valLt x y) (h2 : valLe y z) : valLt x z := by
  cases x <;> cases y <;> cases z <;> simp [valLt, valLe] at h1 h2 ⊢ <;> omega

private lemma valLe_of_valLt {x y : Option Nat} (h : valLt x y) : valLe x y := by
  cases x <;> cases y <;> simp [valLt, valLe] at h ⊢ <;> omega

private lemma valAdd_lt_mono {s : Nat} {x y : Option Nat} (h : valLt x y) :
    valLt (valAdd (some s) x) (valAdd (some s) y) := by
  cases x <;> cases y <;> simp [valLt, valAdd] at h ⊢ <;> omega

private lemma valFinSum_succ (k : Nat) (f : Fin (k + 1) → Option Nat) :
    valFinSum (k + 1) f = valAdd (valFinSum k (fun i => f i.castSucc)) (f (Fin.last k)) := by
  unfold valFinSum
  have hgo : ∀ (m : Nat) (hm : m ≤ k),
      valFinSum.go (k + 1) f m (Nat.le_succ_of_le hm) =
      valFinSum.go k (fun i => f i.castSucc) m hm := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ r ih =>
      intro hm
      simp only [valFinSum.go]
      rw [ih (Nat.le_of_succ_le hm)]
      rfl
  simp only [valFinSum.go]
  rw [hgo k (Nat.le_refl k)]
  rfl

private lemma elemSymm_eq_zero_of_lt (R : ValuedCommRing) :
    ∀ (d : Nat) (lam : Fin d → R.Carrier) (k : Nat), d < k → elemSymm R d lam k = R.zero := by
  intro d
  induction d with
  | zero =>
    intro lam k hk
    cases k with
    | zero => omega
    | succ m => rfl
  | succ m ih =>
    intro lam k hk
    cases k with
    | zero => omega
    | succ r =>
      simp only [elemSymm]
      rw [ih (fun i => lam i.castSucc) (r + 1) (by omega),
          ih (fun i => lam i.castSucc) r (by omega),
          R.mul_comm, R.zero_mul, R.zero_add]

private lemma val_elemSymm_top (R : ValuedCommRing) :
    ∀ (d : Nat) (lam : Fin d → R.Carrier),
      R.val (elemSymm R d lam d) = valFinSum d (fun i => R.val (lam i)) := by
  intro d
  induction d with
  | zero =>
    intro lam; simp [elemSymm, R.val_one, valFinSum, valFinSum.go]
  | succ m ih =>
    intro lam
    simp only [elemSymm]
    rw [elemSymm_eq_zero_of_lt R m (fun i => lam i.castSucc) (m + 1) (by omega),
        R.zero_add, R.val_mul, ih (fun i => lam i.castSucc), valFinSum_succ, valAdd_comm]

private lemma val_add_eq_left_of_lt (R : ValuedCommRing) (a b : R.Carrier)
    (h : valLt (R.val a) (R.val b)) : R.val (R.add a b) = R.val a := by
  have hle1 : valLe (R.val a) (R.val (R.add a b)) :=
    R.val_add_ge a b (R.val a) (valLe_refl _) (valLe_of_valLt h)
  have ha : a = R.add (R.add a b) (R.neg b) := by
    rw [R.add_assoc, R.add_neg, R.add_comm, R.zero_add]
  cases hva : R.val a with
  | none => rw [hva] at h; exact absurd h (by simp [valLt])
  | some va =>
    cases hvab : R.val (R.add a b) with
    | none =>
      have hge : valLe (R.val b) (R.val a) := by
        rw [ha]
        apply R.val_add_ge
        · rw [hvab]; simp [valLe]
        · rw [R.val_neg]; exact valLe_refl _
      rw [hva] at h hge
      cases hvb : R.val b with
      | none => rw [hvb] at hge; simp [valLe] at hge
      | some vb => rw [hvb] at h hge; simp [valLt, valLe] at h hge; omega
    | some vab =>
      rw [hva, hvab] at hle1
      simp only [valLe] at hle1
      by_cases heq : va = vab
      · rw [heq]
      · exfalso
        have hlt_ab : va < vab := by omega
        have hge : valLe (some (va + 1)) (R.val a) := by
          rw [ha]
          apply R.val_add_ge
          · rw [hvab]; simp [valLe]; omega
          · rw [R.val_neg]
            rw [hva] at h
            cases hvb : R.val b with
            | none => simp [valLe]
            | some vb => rw [hvb] at h; simp [valLt, valLe] at h ⊢; omega
        rw [hva] at hge
        simp [valLe] at hge

private lemma newton_lower (R : ValuedCommRing) :
    ∀ (d : Nat) (lam : Fin d → R.Carrier),
      (∀ (i j : Fin d), i.val ≤ j.val → valLe (R.val (lam i)) (R.val (lam j))) →
      ∀ (k : Nat) (hk : k ≤ d),
        valLe (valFinSum k (fun i => R.val (lam ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)))
              (R.val (elemSymm R d lam k)) := by
  intro d
  induction d with
  | zero =>
    intro lam _ k hk
    have : k = 0 := by omega
    subst this
    simp [elemSymm, R.val_one, valFinSum, valFinSum.go, valLe]
  | succ m ih =>
    intro lam hsort k hk
    cases k with
    | zero =>
      simp [elemSymm, R.val_one, valFinSum, valFinSum.go, valLe]
    | succ r =>
      have hsort' : ∀ (i j : Fin m), i.val ≤ j.val →
          valLe (R.val (lam i.castSucc)) (R.val (lam j.castSucc)) :=
        fun i j hij => hsort i.castSucc j.castSucc hij
      simp only [elemSymm]
      apply R.val_add_ge
      · by_cases hr : r + 1 ≤ m
        · exact ih (fun i => lam i.castSucc) hsort' (r + 1) hr
        · rw [elemSymm_eq_zero_of_lt R m (fun i => lam i.castSucc) (r + 1) (by omega), R.val_zero]
          simp [valLe]
      · rw [R.val_mul, valFinSum_succ, valAdd_comm]
        have hih := ih (fun i => lam i.castSucc) hsort' r (by omega)
        have hlast : valLe (R.val (lam ⟨r, by omega⟩)) (R.val (lam (Fin.last m))) :=
          hsort ⟨r, by omega⟩ (Fin.last m) (by simp; omega)
        exact valAdd_mono hlast hih

private lemma newton_break (R : ValuedCommRing) :
    ∀ (d : Nat) (lam : Fin d → R.Carrier),
      (∀ (i j : Fin d), i.val ≤ j.val → valLe (R.val (lam i)) (R.val (lam j))) →
      ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < d),
        valLt (R.val (lam ⟨k - 1, by omega⟩)) (R.val (lam ⟨k, hk2⟩)) →
        R.val (elemSymm R d lam k) =
          valFinSum k (fun i => R.val (lam ⟨i.val, Nat.lt_trans i.isLt hk2⟩)) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ hk2; omega
  | succ m ih =>
    intro lam hsort k hk1 hk2 hlt
    have hsort' : ∀ (i j : Fin m), i.val ≤ j.val →
        valLe (R.val (lam i.castSucc)) (R.val (lam j.castSucc)) :=
      fun i j hij => hsort i.castSucc j.castSucc hij
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    cases hsum : valFinSum (r + 1) (fun i => R.val (lam ⟨i.val, Nat.lt_trans i.isLt hk2⟩)) with
    | none =>
      have hlb := newton_lower R (m + 1) lam hsort (r + 1) (by omega)
      rw [hsum] at hlb
      cases hv : R.val (elemSymm R (m + 1) lam (r + 1)) with
      | none => rfl
      | some _ => rw [hv] at hlb; exact absurd hlb (by simp [valLe])
    | some s =>
      simp only [elemSymm]
      have hfirst : R.val (elemSymm R m (fun i => lam i.castSucc) (r + 1)) = some s := by
        rw [← hsum]
        by_cases hrm : r + 1 = m
        · subst hrm
          exact val_elemSymm_top R (r + 1) (fun i => lam i.castSucc)
        · exact ih (fun i => lam i.castSucc) hsort' (r + 1) (by omega) (by omega) hlt
      have hsec_lt : valLt (some s) (R.val (R.mul (lam (Fin.last m)) (elemSymm R m (fun i => lam i.castSucc) r))) := by
        rw [R.val_mul]
        have hsum_eq : some s = valAdd (valFinSum r (fun i => R.val (lam ⟨i.val, by omega⟩))) (R.val (lam ⟨r, by omega⟩)) := by
          rw [← hsum, valFinSum_succ]
          rfl
        cases hprev : valFinSum r (fun i => R.val (lam ⟨i.val, by omega⟩)) with
        | none =>
          rw [hprev] at hsum_eq; simp [valAdd] at hsum_eq
        | some s0 =>
          rw [hprev] at hsum_eq
          have hlt' : valLt (valAdd (some s0) (R.val (lam ⟨r, by omega⟩)))
                            (valAdd (some s0) (R.val (lam ⟨r + 1, hk2⟩))) :=
            valAdd_lt_mono hlt
          rw [← hsum_eq] at hlt'
          have hlast_le : valLe (R.val (lam ⟨r + 1, hk2⟩)) (R.val (lam (Fin.last m))) :=
            hsort ⟨r + 1, hk2⟩ (Fin.last m) (by simp; omega)
          have hlb_r : valLe (some s0) (R.val (elemSymm R m (fun i => lam i.castSucc) r)) := by
            rw [← hprev]
            exact newton_lower R m (fun i => lam i.castSucc) hsort' r (by omega)
          have hle_sec : valLe (valAdd (some s0) (R.val (lam ⟨r + 1, hk2⟩)))
                               (valAdd (R.val (lam (Fin.last m))) (R.val (elemSymm R m (fun i => lam i.castSucc) r))) := by
            rw [valAdd_comm (R.val (lam (Fin.last m)))]
            exact valAdd_mono hlb_r hlast_le
          exact valLt_of_valLt_valLe hlt' hle_sec
      rw [val_add_eq_left_of_lt R _ _ (by rw [hfirst]; exact hsec_lt), hfirst]

private lemma part2 (R : ValuedCommRing) (d : Nat) (lam : Fin d → R.Carrier)
    (hsort : ∀ (i j : Fin d), i.val ≤ j.val → valLe (R.val (lam i)) (R.val (lam j))) :
    (∀ (k : Nat) (hk : k ≤ d),
      valLe (valFinSum k (fun i => R.val (lam ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)))
            (R.val (elemSymm R d lam k))) ∧
    (∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < d),
      valLt (R.val (lam ⟨k - 1, by omega⟩)) (R.val (lam ⟨k, hk2⟩)) →
      R.val (elemSymm R d lam k) =
        valFinSum k (fun i => R.val (lam ⟨i.val, Nat.lt_trans i.isLt hk2⟩))) :=
  ⟨newton_lower R d lam hsort, newton_break R d lam hsort⟩

-- Parts 3 & 4: Concrete Eichler-Selberg & p-adic valuations
private lemma matMul_hecke23_comm (p q : Nat) (hp : p ∈ [2, 3, 5, 7]) (hq : q ∈ [2, 3, 5, 7]) :
    matMul (heckeS2_23 p) (heckeS2_23 q) = matMul (heckeS2_23 q) (heckeS2_23 p) := by
  funext i j
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;>
  rcases hq with rfl | rfl | rfl | rfl <;>
  fin_cases i <;> fin_cases j <;> decide

private lemma part3 :
    (∀ p ∈ [2, 3, 5, 7], esTraceSum24 11 p % 24 = 0 ∧ esTrace 11 p = f11Coeff p)
    ∧ padicValInt 3 (f11Coeff 3) = some 0
    ∧ padicValInt 2 (f11Coeff 2) = some 1
    ∧ padicValInt 5 (f11Coeff 5) = some 0
    ∧ (∀ p ∈ [2, 3, 5, 7], ∀ q ∈ [2, 3, 5, 7],
        matMul (heckeS2_23 p) (heckeS2_23 q) = matMul (heckeS2_23 q) (heckeS2_23 p))
    ∧ (∀ p ∈ [2, 3, 5, 7],
        esTraceSum24 23 p % 24 = 0 ∧ matTrace (heckeS2_23 p) = esTrace 23 p)
    ∧ padicValInt 2 (matTrace (heckeS2_23 2)) = some 0
    ∧ padicValInt 2 (det2 (heckeS2_23 2)) = some 0
    ∧ padicValInt 3 (matTrace (heckeS2_23 3)) = none
    ∧ padicValInt 3 (det2 (heckeS2_23 3)) = some 0
    ∧ padicValInt 5 (matTrace (heckeS2_23 5)) = some 0
    ∧ padicValInt 5 (det2 (heckeS2_23 5)) = some 0 := by
  refine ⟨by decide, by decide, by decide, by decide,
    fun p hp q hq => matMul_hecke23_comm p q hp hq,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma part4 :
    (∀ p ∈ [2, 3, 5, 7],
      esTraceSum24 37 p % 24 = 0 ∧ matTrace (heckeS2_37 p) = esTrace 37 p)
    ∧ padicValInt 2 (matTrace (heckeS2_37 2)) = some 1
    ∧ padicValInt 2 (det2 (heckeS2_37 2)) = none
    ∧ padicValInt 3 (matTrace (heckeS2_37 3)) = some 0
    ∧ padicValInt 3 (det2 (heckeS2_37 3)) = some 1
    ∧ padicValInt 5 (matTrace (heckeS2_37 5)) = some 0
    ∧ padicValInt 5 (det2 (heckeS2_37 5)) = none
    ∧ padicValInt 7 (matTrace (heckeS2_37 7)) = some 0
    ∧ padicValInt 7 (det2 (heckeS2_37 7)) = some 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end OMA_mo_512891

theorem OMA.solution : type_of% @OMA.S_mo_512891.main := by
  exact ⟨OMA_mo_512891.part1, OMA_mo_512891.part2, OMA_mo_512891.part3, OMA_mo_512891.part4⟩
