import OMAStatements.S_mo_204340
import Mathlib

namespace W209

open OMA.S_mo_204340

lemma ite_forall_prod {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    [Decidable (∀ k, P k)] :
    (if ∀ k, P k then (1:ℤ) else 0) = ∏ k, if P k then (1:ℤ) else 0 := by
  rw [Fintype.prod_boole]
  split_ifs <;> rfl

lemma moeb_sum (e : ℕ) :
    (∑ d ∈ e.divisors, ArithmeticFunction.moebius d) = if e = 1 then 1 else 0 := by
  have h := congrArg (fun f => f e) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

lemma moeb_key (D N c : ℕ) (hN : 0 < N) (hc : 0 < c) (hcN : c ∣ N) :
    (∑ d ∈ (N / c).divisors,
        ArithmeticFunction.moebius d * (if c * d ∣ D then (1:ℤ) else 0))
      = if D.gcd N = c then 1 else 0 := by
  have hgN : D.gcd N ∣ N := Nat.gcd_dvd_right D N
  have hg0 : 0 < D.gcd N := Nat.gcd_pos_of_pos_right D hN
  have step : ∀ d ∈ (N / c).divisors, (c * d ∣ D ↔ c * d ∣ D.gcd N) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hcd : c * d ∣ N := by
      obtain ⟨e, he⟩ := hd.1
      exact ⟨e, by rw [mul_assoc, ← he, Nat.mul_div_cancel' hcN]⟩
    constructor
    · intro h; exact Nat.dvd_gcd h hcd
    · intro h; exact h.trans (Nat.gcd_dvd_left D N)
  rw [Finset.sum_congr rfl (fun d hd => by rw [if_congr (step d hd) rfl rfl])]
  by_cases hcg : c ∣ D.gcd N
  · obtain ⟨e, he⟩ := hcg
    have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; omega
    have heN : e ∣ N / c := by
      rw [Nat.dvd_div_iff_mul_dvd hcN, ← he]; exact hgN
    have hNc : N / c ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hN hcN) hc).ne'
    have key : ∀ d, (c * d ∣ D.gcd N ↔ d ∣ e) := by
      intro d; rw [he]; exact Nat.mul_dvd_mul_iff_left hc
    simp_rw [key, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hf : (N / c).divisors.filter (· ∣ e) = e.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨-, -⟩, h3⟩; exact ⟨h3, he0⟩
      · rintro ⟨h3, -⟩; exact ⟨⟨h3.trans heN, hNc⟩, h3⟩
    rw [hf, moeb_sum, he]
    congr 1
    apply propext
    constructor
    · rintro rfl; rw [mul_one]
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hc (h.trans (mul_one c).symm)
  · rw [if_neg (by rintro h; exact hcg (h ▸ dvd_refl c))]
    apply Finset.sum_eq_zero
    intro d _
    rw [if_neg, mul_zero]
    intro h
    exact hcg ((Dvd.intro d rfl).trans h)

lemma minor_bound {m n k K : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hA : InBox K A)
    (ij : MinorIndex m n k) : (minor A ij).natAbs ≤ k.factorial * K ^ k := by
  have h := Matrix.det_le (A := A.submatrix ij.1 ij.2) (abv := AbsoluteValue.abs)
    (x := (K:ℤ)) (fun i j => by
      simp only [Matrix.submatrix_apply, AbsoluteValue.abs_apply]
      have := hA (ij.1 i) (ij.2 j)
      rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Int.abs_eq_natAbs] at h
  unfold minor
  exact_mod_cast h

lemma dd_le {m n k K : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hA : InBox K A)
    (hD : determinantalDivisor A k ≠ 0) :
    determinantalDivisor A k ≤ k.factorial * K ^ k := by
  have : ∃ ij : MinorIndex m n k, (minor A ij).natAbs ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hD
    unfold determinantalDivisor
    rw [Finset.gcd_eq_zero_iff]
    intro ij _
    exact hc ij
  obtain ⟨ij, hij⟩ := this
  have h1 : determinantalDivisor A k ∣ (minor A ij).natAbs :=
    Finset.gcd_dvd (Finset.mem_univ ij)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hij) h1
  have := minor_bound A hA ij
  omega

lemma gcd_eq_of {m n k K : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hA : InBox K A) :
    (determinantalDivisor A k).gcd (testModulus K k) =
      if determinantalDivisor A k = 0 then testModulus K k else determinantalDivisor A k := by
  split_ifs with h
  · rw [h, Nat.gcd_zero_left]
  · apply Nat.gcd_eq_left
    unfold testModulus
    apply Nat.dvd_factorial (Nat.pos_of_ne_zero h)
    have := dd_le A hA h
    omega

lemma lt_mod {m n k K : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hA : InBox K A)
    (hD : determinantalDivisor A k ≠ 0) : determinantalDivisor A k < testModulus K k := by
  have := dd_le A hA hD
  have := Nat.self_le_factorial (k.factorial * K ^ k + 1)
  unfold testModulus
  omega

lemma gcd_eq_iff {m n k K : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (hA : InBox K A)
    (hB : InBox K B) :
    (determinantalDivisor A k).gcd (testModulus K k) =
      (determinantalDivisor B k).gcd (testModulus K k) ↔
      determinantalDivisor A k = determinantalDivisor B k := by
  constructor
  · intro h
    rw [gcd_eq_of A hA, gcd_eq_of B hB] at h
    by_cases h1 : determinantalDivisor A k = 0 <;>
      by_cases h2 : determinantalDivisor B k = 0 <;> simp only [h1, h2, if_true, if_false] at h
    · rw [h1, h2]
    · have := lt_mod B hB h2; omega
    · have := lt_mod A hA h1; omega
    · exact h
  · intro h; rw [h]

lemma box_card {m n K : ℕ} (P : Matrix (Fin m) (Fin n) ℤ → Prop) [DecidablePred P] :
    Nat.card {A : Matrix (Fin m) (Fin n) ℤ // InBox K A ∧ P A} =
      (Finset.univ.filter
        (fun R : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)) => P (shiftEntries K R))).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun R => ⟨shiftEntries K R.1, fun i j => ?_, R.2⟩) ⟨?_, ?_⟩
  · have := (R.1 i j).isLt
    simp only [shiftEntries]
    omega
  · intro R1 R2 h
    apply Subtype.ext
    funext i j
    have := congrFun (congrFun (congrArg Subtype.val h) i) j
    simp only [shiftEntries] at this
    apply Fin.ext
    omega
  · intro A
    refine ⟨⟨fun i j => ⟨(A.1 i j + K).toNat, ?_⟩, ?_⟩, ?_⟩
    · have := A.2.1 i j
      omega
    · have : shiftEntries K (fun i j => (⟨(A.1 i j + K).toNat, by
          have := A.2.1 i j
          omega⟩ : Fin (2 * K + 1))) = A.1 := by
        funext i j
        simp only [shiftEntries]
        have := A.2.1 i j
        omega
      rw [this]; exact A.2.2
    · apply Subtype.ext
      funext i j
      simp only [shiftEntries]
      have := A.2.1 i j
      omega

lemma fin_count (L q : ℕ) (hq : 0 < q) (r : Fin q) :
    (Finset.univ.filter (fun x : Fin L => x.val % q = r.val)).card = liftWeight L q r.val := by
  have h1 : (Finset.univ.filter (fun x : Fin L => x.val % q = r.val)).card =
      ((Finset.range L).filter (fun x => x ≡ r.val [MOD q])).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      have hx2 := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 x.isLt, ?_⟩
      show x.val % q = r.val % q
      rw [hx2, Nat.mod_eq_of_lt r.isLt]
    · intro a _ b _ h; exact Fin.ext h
    · intro y hy
      have hy1 := Finset.mem_range.1 (Finset.mem_filter.1 hy).1
      have hy2 : y % q = r.val % q := (Finset.mem_filter.1 hy).2
      refine ⟨⟨y, hy1⟩, ?_, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show y % q = r.val
      rw [hy2, Nat.mod_eq_of_lt r.isLt]
  rw [h1, ← Nat.count_eq_card_filter_range (fun x => x ≡ r.val [MOD q]) L,
    Nat.count_modEq_card _ hq, Nat.mod_eq_of_lt r.isLt]
  rfl

lemma minor_mod {m n k K L q t : ℕ} (ht : t ∣ q) (R' : Matrix (Fin m) (Fin n) (Fin L))
    (R : Matrix (Fin m) (Fin n) (Fin q)) (h : ∀ i j, (R' i j).val % q = (R i j).val)
    (ij : MinorIndex m n k) :
    (t:ℤ) ∣ minor (shiftEntries K R') ij ↔ (t:ℤ) ∣ minor (shiftEntries K R) ij := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold minor
  rw [← eq_intCast (Int.castRingHom (ZMod t)), ← eq_intCast (Int.castRingHom (ZMod t)),
    RingHom.map_det, RingHom.map_det]
  have : (Int.castRingHom (ZMod t)).mapMatrix ((shiftEntries K R').submatrix ij.1 ij.2) =
      (Int.castRingHom (ZMod t)).mapMatrix ((shiftEntries K R).submatrix ij.1 ij.2) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, shiftEntries,
      eq_intCast, Int.cast_sub, Int.cast_natCast]
    congr 1
    rw [ZMod.natCast_eq_natCast_iff', ← h, Nat.mod_mod_of_dvd _ ht]
  rw [this]

lemma cc_eq {m n K : ℕ} (t : Fin (min m n) → ℕ) (ht : ∀ k, 0 < t k) :
    congruenceCount m n K t =
      ∑ R : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)),
        (if ∀ k : Fin (min m n), t k ∣ determinantalDivisor (shiftEntries K R) (k.val + 1)
          then (1:ℤ) else 0) := by
  classical
  unfold congruenceCount
  simp only []
  set q := Finset.univ.lcm t with hqdef
  have hq : 0 < q := by
    apply Nat.pos_of_ne_zero
    rw [hqdef, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    exact (ht k).ne' hk
  have htq : ∀ k, t k ∣ q := fun k => Finset.dvd_lcm (Finset.mem_univ k)
  let red : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)) → Matrix (Fin m) (Fin n) (Fin q) :=
    fun R' i j => ⟨(R' i j).val % q, Nat.mod_lt _ hq⟩
  have hcond : ∀ R', ((∀ k : Fin (min m n), t k ∣ determinantalDivisor (shiftEntries K R')
      (k.val + 1)) ↔ ∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
        (t k : ℤ) ∣ minor (shiftEntries K (red R')) ij) := by
    intro R'
    apply forall_congr'
    intro k
    unfold determinantalDivisor
    rw [Finset.dvd_gcd_iff]
    apply forall_congr'
    intro ij
    simp only [Finset.mem_univ, true_implies]
    rw [← Int.natCast_dvd]
    exact minor_mod (htq k) R' (red R') (fun i j => rfl) ij
  simp_rw [hcond]
  rw [← Finset.sum_fiberwise Finset.univ red]
  apply Finset.sum_congr rfl
  intro R _
  have hfib : ∀ R' ∈ Finset.univ.filter (fun R' => red R' = R),
      (if ∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
        (t k : ℤ) ∣ minor (shiftEntries K (red R')) ij then (1:ℤ) else 0) =
      (if ∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
        (t k : ℤ) ∣ minor (shiftEntries K R) ij then (1:ℤ) else 0) := by
    intro R' hR'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR'
    rw [hR']
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hc
  · rw [mul_one]
    have hcard : (Finset.univ.filter (fun R' => red R' = R)).card =
        ∏ i : Fin m, ∏ j : Fin n,
          (Finset.univ.filter (fun x : Fin (2 * K + 1) => x.val % q = (R i j).val)).card := by
      simp_rw [← Fintype.card_piFinset]
      apply Finset.card_bij (fun R' _ => (fun i j => R' i j : Fin m → Fin n → Fin (2 * K + 1)))
      · intro R' hR'
        have h := (Finset.mem_filter.1 hR').2
        rw [Fintype.mem_piFinset]
        intro i
        rw [Fintype.mem_piFinset]
        intro j
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [← h]
      · intro a _ b _ h
        funext i j
        exact congrFun (congrFun h i) j
      · intro F hF
        refine ⟨fun i j => F i j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        funext i j
        rw [Fintype.mem_piFinset] at hF
        have := hF i
        rw [Fintype.mem_piFinset] at this
        exact Fin.ext (Finset.mem_filter.1 (this j)).2
    rw [hcard]
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    rw [fin_count _ _ hq]
  · simp

end W209

theorem OMA.solution : type_of% @OMA.S_mo_204340.main := by
  classical
  intro m n K B hB hS
  rw [W209.box_card]
  have hN : ∀ k : Fin (min m n), 0 < OMA.S_mo_204340.testModulus K (k.val + 1) :=
    fun k => Nat.factorial_pos _
  unfold OMA.S_mo_204340.smithCount
  simp only []
  have ht : ∀ d ∈ Fintype.piFinset (fun k : Fin (min m n) =>
      (OMA.S_mo_204340.testModulus K (k.val + 1) /
        (OMA.S_mo_204340.determinantalDivisor B (k.val + 1)).gcd
          (OMA.S_mo_204340.testModulus K (k.val + 1))).divisors), ∀ k,
      0 < (OMA.S_mo_204340.determinantalDivisor B (k.val + 1)).gcd
          (OMA.S_mo_204340.testModulus K (k.val + 1)) * d k := by
    intro d hd k
    rw [Fintype.mem_piFinset] at hd
    have := Nat.pos_of_mem_divisors (hd k)
    have := Nat.gcd_pos_of_pos_right (OMA.S_mo_204340.determinantalDivisor B (k.val + 1)) (hN k)
    positivity
  rw [Finset.sum_congr rfl (fun d hd => by rw [W209.cc_eq _ (ht d hd)])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro R _
  rw [Finset.sum_congr rfl (fun x _ => by
    rw [W209.ite_forall_prod, ← Finset.prod_mul_distrib])]
  rw [← Finset.prod_univ_sum (fun k : Fin (min m n) =>
      (OMA.S_mo_204340.testModulus K (k.val + 1) /
        (OMA.S_mo_204340.determinantalDivisor B (k.val + 1)).gcd
          (OMA.S_mo_204340.testModulus K (k.val + 1))).divisors)
    (fun k d => ArithmeticFunction.moebius d *
      if (OMA.S_mo_204340.determinantalDivisor B (k.val + 1)).gcd
          (OMA.S_mo_204340.testModulus K (k.val + 1)) * d ∣
        OMA.S_mo_204340.determinantalDivisor (OMA.S_mo_204340.shiftEntries K R) (k.val + 1)
      then (1:ℤ) else 0)]
  have hinbox : OMA.S_mo_204340.InBox K (OMA.S_mo_204340.shiftEntries K R) := by
    intro i j
    have := (R i j).isLt
    simp only [OMA.S_mo_204340.shiftEntries]
    omega
  rw [Finset.prod_congr rfl (fun k _ => W209.moeb_key _ _ _ (hN k)
    (Nat.gcd_pos_of_pos_right _ (hN k)) (Nat.gcd_dvd_right _ _))]
  rw [← W209.ite_forall_prod]
  simp_rw [W209.gcd_eq_iff _ _ hinbox hB]
  simp only [OMA.S_mo_204340.HasSmithNormalForm, hS, true_and]
