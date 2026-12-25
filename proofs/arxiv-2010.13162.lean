import OMAStatements.S_arxiv_2010_13162
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2010_13162 Equiv

lemma nc (n : ℕ) (w : BraidWord n) :
    numComponents n w = Nat.card (Quotient (Perm.SameCycle.setoid (braidPerm n w))) := by
  unfold numComponents
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) ?_)
  intro a b
  show a ∈ MulAction.orbit (Subgroup.zpowers (braidPerm n w)) b ↔ Perm.SameCycle (braidPerm n w) a b
  rw [Perm.sameCycle_comm]
  constructor
  · rintro ⟨⟨g, k, rfl⟩, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    exact ⟨⟨_, k, rfl⟩, h⟩

lemma bp (n : ℕ) (w : BraidWord n) : braidPerm n w = (w.map (fun e => adjSwap e.1)).prod := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    rfl

lemma bpa (n : ℕ) (a b : BraidWord n) : braidPerm n (a ++ b) = braidPerm n a * braidPerm n b := by
  simp [bp]

lemma conj (n : ℕ) (a b : BraidWord n) : numComponents n (a ++ b) = numComponents n (b ++ a) := by
  rw [nc, nc, bpa, bpa]
  set f := braidPerm n a
  set g := braidPerm n b
  have h : g * f = f⁻¹ * (f * g) * (f⁻¹)⁻¹ := by group
  refine Nat.card_congr (Quotient.congr (f⁻¹ : Perm (Fin n)) ?_)
  intro x y
  show Perm.SameCycle (f * g) x y ↔ Perm.SameCycle (g * f) (f⁻¹ x) (f⁻¹ y)
  rw [h, Perm.sameCycle_conj]
  simp

lemma lift (n : ℕ) (w : BraidWord n) :
    (∀ i : Fin n, braidPerm (n+1) (liftWord n w) i.castSucc = (braidPerm n w i).castSucc) ∧
    braidPerm (n+1) (liftWord n w) (Fin.last n) = Fin.last n := by
  induction w with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : braidPerm (n+1) (liftWord n (a :: l))
        = adjSwap (n := n+1) ⟨a.1.1, by omega⟩ * braidPerm (n+1) (liftWord n l) := rfl
    have e2 : braidPerm n (a :: l) = adjSwap a.1 * braidPerm n l := rfl
    have ha := a.1.2
    constructor
    · intro i
      rw [e1, e2, Perm.mul_apply, Perm.mul_apply, h1]
      exact (Fin.castSucc_injective n).swap_apply ⟨a.1.1, by omega⟩ ⟨a.1.1+1, by omega⟩ _
    · rw [e1, Perm.mul_apply, h2]
      apply swap_apply_of_ne_of_ne
      · intro h
        have := congrArg Fin.val h
        simp at this
        omega
      · intro h
        have := congrArg Fin.val h
        simp at this
        omega

lemma stab (n : ℕ) (hn : 1 ≤ n) (w : BraidWord n) (b : Bool) :
    numComponents (n+1) ((⟨n - 1, by omega⟩, b) :: liftWord n w) = numComponents n w := by
  rw [nc, nc]
  set σ := braidPerm n w with hσ
  set π := braidPerm (n+1) ((⟨n - 1, by omega⟩, b) :: liftWord n w) with hπ
  let a : Fin n := ⟨n-1, by omega⟩
  have hsw : adjSwap (n := n+1) ⟨n-1, by omega⟩ = swap a.castSucc (Fin.last n) := by
    unfold adjSwap
    congr 1
    exact Fin.ext (by simp; omega)
  have e1 : π = swap a.castSucc (Fin.last n) * braidPerm (n+1) (liftWord n w) := by
    rw [← hsw]; rfl
  obtain ⟨l1, l2⟩ := lift n w
  have pc : ∀ i : Fin n, π i.castSucc = if σ i = a then Fin.last n else (σ i).castSucc := by
    intro i
    rw [e1, Perm.mul_apply, l1, ← hσ]
    split_ifs with h
    · rw [h, swap_apply_left]
    · exact swap_apply_of_ne_of_ne (fun e => h (Fin.castSucc_injective n e))
        (Fin.castSucc_lt_last _).ne
  have pl : π (Fin.last n) = a.castSucc := by
    rw [e1, Perm.mul_apply, l2, swap_apply_right]
  let f : Fin (n+1) → Fin n := Fin.lastCases a (fun i => i)
  have fc : ∀ i : Fin n, f i.castSucc = i := fun i => by simp [f]
  have fl : f (Fin.last n) = a := by simp [f]
  have step : ∀ x, Perm.SameCycle σ (f x) (f (π x)) := by
    intro x
    induction x using Fin.lastCases with
    | last =>
      rw [pl, fc, fl]
    | cast i =>
      have : f (π i.castSucc) = σ i := by
        rw [pc]
        split_ifs with h
        · rw [fl, h]
        · rw [fc]
      rw [this, fc]
      exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have down : ∀ x y, Perm.SameCycle π x y → Perm.SameCycle σ (f x) (f y) := by
    intro x y h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    subst hk
    clear h
    induction k with
    | zero => exact Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (step _)
  have one : ∀ x, Perm.SameCycle π x (π x) := fun x =>
    Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have la : Perm.SameCycle π (Fin.last n) a.castSucc := pl ▸ one _
  have ustep : ∀ i, Perm.SameCycle π i.castSucc (σ i).castSucc := by
    intro i
    have h1 := one i.castSucc
    rw [pc] at h1
    split_ifs at h1 with h
    · rw [h]; exact h1.trans la
    · exact h1
  have up : ∀ x y, Perm.SameCycle σ x y → Perm.SameCycle π x.castSucc y.castSucc := by
    intro x y h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    subst hk
    clear h
    induction k with
    | zero => exact Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (ustep _)
  have back : ∀ x, Perm.SameCycle π (f x).castSucc x := by
    intro x
    induction x using Fin.lastCases with
    | last => rw [fl]; exact la.symm
    | cast i => rw [fc]
  let s1 := Perm.SameCycle.setoid π
  let s2 := Perm.SameCycle.setoid σ
  refine Nat.card_congr
    { toFun := Quotient.map (sa := s1) (sb := s2) f (fun x y h => down x y h)
      invFun := Quotient.map (sa := s2) (sb := s1) Fin.castSucc (fun x y h => up x y h)
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact Quotient.sound (s := s1) (back x)
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      refine Quotient.sound (s := s2) ?_
      show Perm.SameCycle σ (f x.castSucc) x
      rw [fc]

lemma rot (k : ℕ) : braidPerm (k+1) (torusStep (k+1)) = finRotate (k+1) := by
  let g : ℕ → Perm (Fin (k+1)) := fun j =>
    if h : j < k then swap ⟨j, by omega⟩ ⟨j+1, by omega⟩ else 1
  have hg : braidPerm (k+1) (torusStep (k+1)) = ((List.range k).map g).prod := by
    rw [bp]
    congr 1
    apply List.ext_getElem
    · simp [torusStep]
    · intro i h1 h2
      have hi : i < k := by simpa using h2
      simp [torusStep, g, hi, adjSwap]
  have key : ∀ j, j ≤ k → ∀ x : Fin (k+1), ((((List.range j).map g).prod) x).val
      = if x.val < j then x.val + 1 else if x.val = j then 0 else x.val := by
    intro j
    induction j with
    | zero =>
      intro _ x
      simp only [List.range_zero, List.map_nil, List.prod_nil, Perm.one_apply, Nat.not_lt_zero, if_false]
      split_ifs <;> omega
    | succ j ih =>
      intro hj x
      have hj' : j < k := by omega
      rw [List.range_succ, List.map_append, List.prod_append, Perm.mul_apply, ih (by omega)]
      have : ((List.map g [j]).prod x).val = if x.val = j then j+1 else if x.val = j+1 then j else x.val := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, g, dif_pos hj']
        rw [swap_apply_def]
        simp only [Fin.ext_iff]
        split_ifs <;> simp_all
      rw [this]
      split_ifs <;> omega
  rw [hg]
  refine Equiv.ext fun x => Fin.ext ?_
  rw [key k le_rfl, coe_finRotate]
  have := x.2
  simp only [Fin.ext_iff, Fin.val_last]
  split_ifs <;> omega

lemma torusPerm (p q : ℕ) : braidPerm p (torusBraid p q) = braidPerm p (torusStep p) ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have : torusBraid p (q+1) = torusStep p ++ torusBraid p q := by
      simp [torusBraid, List.replicate_succ]
    rw [this, bpa, ih, pow_succ']

lemma count (k q : ℕ) : Nat.card (Quotient (Perm.SameCycle.setoid (finRotate (k+1) ^ q)))
    = Nat.gcd (k+1) q := by
  let c : ZMod (k+1) := (q : ZMod (k+1))
  let T : Perm (ZMod (k+1)) := Equiv.addRight c
  have hT : (finRotate (k+1) ^ q : Perm (Fin (k+1))) = T := by
    have h1 : (finRotate (k+1) : Perm (Fin (k+1))) = (Equiv.addRight (1 : ZMod (k+1))) := by
      refine Equiv.ext fun x => ?_
      exact finRotate_succ_apply x
    rw [h1]
    show (Equiv.addRight (1 : ZMod (k+1))) ^ q = T
    refine Equiv.ext fun x => ?_
    rw [Equiv.Perm.coe_pow, Equiv.coe_addRight, add_right_iterate]
    simp [T, c]
  rw [hT]
  show Nat.card (Quotient (Perm.SameCycle.setoid T)) = _
  let H := AddSubgroup.zmultiples c
  have e : Nat.card (Quotient (Perm.SameCycle.setoid T)) = Nat.card (ZMod (k+1) ⧸ H) := by
    refine Nat.card_congr (Quotient.congr (Equiv.refl _) ?_)
    intro a b
    show Perm.SameCycle T a b ↔ QuotientAddGroup.leftRel H a b
    rw [QuotientAddGroup.leftRel_apply]
    refine exists_congr fun i => ?_
    show (T ^ i) a = b ↔ i • c = -a + b
    have : (T ^ i) a = a + i • c := by
      have key : ∀ (j : ℤ) (x : ZMod (k+1)), (T ^ j) x = x + j • c := by
        intro j
        induction j using Int.induction_on with
        | zero => simp
        | succ j ih =>
          intro x
          rw [zpow_add_one, Equiv.Perm.mul_apply, ih, add_zsmul, one_zsmul]
          show x + c + (j:ℤ) • c = _
          abel
        | pred j ih =>
          intro x
          have hi : (T⁻¹) x = x - c := by
            rw [Equiv.Perm.inv_def]
            exact (Equiv.symm_apply_eq T).2 (show x = x - c + c by abel)
          rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hi, sub_zsmul, one_zsmul]
          abel
      exact key i a
    rw [this, eq_neg_add_iff_add_eq]
  rw [e]
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  rw [Nat.card_zmod, Nat.card_zmultiples, ZMod.addOrderOf_coe q (Nat.succ_ne_zero k)] at h2
  have hd : Nat.gcd (k+1) q ∣ k+1 := Nat.gcd_dvd_left _ _
  have hpos : 0 < (k+1) / Nat.gcd (k+1) q :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.gcd_pos_of_pos_left _ (by omega))
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.symm.trans (Nat.mul_div_cancel' hd).symm)

lemma wr {n : ℕ} (w : BraidWord n) : writhe w ≤ w.length ∧ (writhe w = w.length ↔ isPositive w) := by
  induction w with
  | nil => simp [writhe, isPositive]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih
    have : writhe (a :: l) = (if a.2 then (1:ℤ) else -1) + writhe l := by simp [writhe]
    have hp : isPositive (a :: l) ↔ a.2 = true ∧ isPositive l := by
      simp [isPositive]
    rw [this, hp, ← h2, List.length_cons]
    push_cast
    cases a.2
    · simp
      omega
    · simp
      omega

lemma wra {n : ℕ} (a b : BraidWord n) : writhe (a ++ b) = writhe a + writhe b := by
  simp [writhe]

lemma wrl (n : ℕ) (w : BraidWord n) : writhe (liftWord n w) = writhe w := by
  simp [writhe, liftWord, Function.comp_def]

end OMA_H_S

open OMA.S_arxiv_2010_13162 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_13162.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n w
    have := wr w
    unfold selfLinking canonicalSeifertChi
    refine ⟨by omega, ?_⟩
    rw [← this.2]
    omega
  · intro n hn w
    have h1 : writhe (posStabilize n hn w) = 1 + writhe w := by
      rw [← wrl n w]; simp [posStabilize, writhe]
    have h2 : writhe (negStabilize n hn w) = -1 + writhe w := by
      rw [← wrl n w]; simp [negStabilize, writhe]
    refine ⟨?_, ?_, ?_, stab n hn w true, stab n hn w false⟩
    · unfold selfLinking; rw [h1]; push_cast; ring
    · unfold selfLinking; rw [h2]; push_cast; ring
    · simp [canonicalSeifertChi, posStabilize, liftWord]
  · intro n a b
    refine ⟨?_, conj n a b⟩
    unfold selfLinking
    rw [wra, wra, add_comm (writhe a)]
  · intro n m hn hm a b
    have h1 : writhe (braidConnectSum n m hn hm a b) = writhe a + writhe b := by
      simp [braidConnectSum, writhe, Function.comp_def]
    have h2 : (braidConnectSum n m hn hm a b).length = a.length + b.length := by
      simp [braidConnectSum]
    have h3 : ((n + m - 1 : ℕ) : ℤ) = n + m - 1 := by omega
    unfold selfLinking canonicalSeifertChi
    rw [h1, h2, h3]
    push_cast
    constructor <;> ring
  · intro p q hp
    have hpos : isPositive (torusBraid p q) := by
      intro e he
      simp only [torusBraid, List.mem_flatten, List.mem_replicate] at he
      obtain ⟨l, ⟨_, rfl⟩, h⟩ := he
      simp only [torusStep, List.mem_map] at h
      obtain ⟨i, _, rfl⟩ := h
      rfl
    have hlen : (torusBraid p q).length = q * (p - 1) := by
      simp [torusBraid, torusStep]
    have hw := (wr (torusBraid p q)).2.2 hpos
    have hc : ((q * (p-1) : ℕ) : ℤ) = q * ((p:ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
    have hsl : selfLinking p (torusBraid p q) = (p : ℤ) * q - p - q := by
      unfold selfLinking
      rw [hw, hlen, hc]; ring
    have hchi : canonicalSeifertChi p (torusBraid p q) = (p : ℤ) + q - p * q := by
      unfold canonicalSeifertChi
      rw [hlen, hc]; ring
    refine ⟨hpos, hsl, hchi, ?_, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
      rw [nc, torusPerm, rot]
      exact count k q
    · intro χ h
      rw [hsl] at h
      rw [hchi]; omega
    · intro g hq h
      rw [hsl] at h
      have : (((p-1)*(q-1) : ℕ) : ℤ) ≤ ((2*g : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_sub hq]
        push_cast
        linarith
      exact_mod_cast this
