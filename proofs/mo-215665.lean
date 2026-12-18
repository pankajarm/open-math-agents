import OMAStatements.S_mo_215665
import Mathlib
-- Credit: @pankajarm

namespace OMA.X233w2E

open OMA.S_mo_215665

/-! ## Part 4 -/

theorem part4 : ∀ (d : Nat) (h : Nat → Nat),
      1 ≤ d → 1 ≤ h 0 →
      (∀ k : Nat, h k ≤ h (k + 1)) →
      (∀ k : Nat, h k ≤ d) →
      (∀ k : Nat, h (k + 1) = h k → h k = d) →
      ∀ k : Nat, d - 1 ≤ k → h k = d := by
  intro d h hd h0 hmono hle hpers
  have key : ∀ k, min (k + 1) d ≤ h k := by
    intro k
    induction k with
    | zero => simp; omega
    | succ k ih =>
      have := hmono k
      have := hle (k + 1)
      by_cases heq : h (k + 1) = h k
      · have := hpers k heq
        omega
      · omega
  intro k hk
  have := key k
  have := hle k
  omega

/-! ## Monomial tools -/

theorem natFinSum_eq : ∀ (k : ℕ) (f : Fin k → ℕ), natFinSum k f = ∑ i, f i
  | 0, f => by simp [natFinSum]
  | k + 1, f => by
    rw [natFinSum, natFinSum_eq k, Fin.sum_univ_castSucc]

theorem deg_eq {n : ℕ} (m : Mono n) : monoDeg m = ∑ i, m i := natFinSum_eq _ _

theorem deg3 (m : Mono 2) : monoDeg m = m 0 + m 1 + m 2 := by
  rw [deg_eq, Fin.sum_univ_three]

def dec {n : ℕ} (j : Fin (n + 1)) (m : Mono n) : Mono n := Function.update m j (m j - 1)

theorem dec_apply {n : ℕ} (j i : Fin (n + 1)) (m : Mono n) :
    dec j m i = if i = j then m i - 1 else m i := by
  unfold dec
  rw [Function.update_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem mulVar_dec {n : ℕ} (j : Fin (n + 1)) (m : Mono n) (h : 1 ≤ m j) :
    mulVar j (dec j m) = m := by
  funext i
  simp only [mulVar, dec_apply]
  split_ifs with h1
  · subst h1; omega
  · rfl

theorem deg_dec {n : ℕ} (j : Fin (n + 1)) (m : Mono n) (h : 1 ≤ m j) :
    monoDeg (dec j m) + 1 = monoDeg m := by
  rw [deg_eq, deg_eq]
  have h1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ (dec j m) (Finset.mem_univ j)
  have h3 : ∑ x ∈ Finset.univ.erase j, dec j m x = ∑ x ∈ Finset.univ.erase j, m x :=
    Finset.sum_congr rfl fun x hx => by
      rw [dec_apply, if_neg (Finset.ne_of_mem_erase hx)]
  have h4 : dec j m j = m j - 1 := by rw [dec_apply, if_pos rfl]
  omega

theorem le_deg {n : ℕ} (m : Mono n) (i : Fin (n + 1)) : m i ≤ monoDeg m := by
  rw [deg_eq]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem le_mulVar {n : ℕ} (j i : Fin (n + 1)) (m : Mono n) : m i ≤ mulVar j m i := by
  simp only [mulVar]; split_ifs <;> omega

theorem surj_of {n : ℕ} (I : Mono n → Prop) (k : ℕ)
    (h : ∀ m : Mono n, monoDeg m = k + 1 → I m → ∃ j, 1 ≤ m j ∧ I (dec j m)) :
    MonoMulSurj n I k := by
  intro m hm hI
  obtain ⟨j, hj, hI'⟩ := h m hm hI
  refine ⟨j, dec j m, ?_, hI', mulVar_dec j m hj⟩
  have := deg_dec j m hj
  omega

/-! ## Part 2 -/

theorem part2 : ∀ (n d : Nat), 1 ≤ d →
      (∀ k : Nat, d ≤ k → MonoMulSurj n (hypersurfaceIdeal n d) k) ∧
      ¬ MonoMulSurj n (hypersurfaceIdeal n d) (d - 1) := by
  intro n d hd
  refine ⟨fun k hk => surj_of _ _ fun m hm hI => ?_, ?_⟩
  · unfold hypersurfaceIdeal at hI ⊢
    set z : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    by_cases h0 : d + 1 ≤ m z
    · refine ⟨z, by omega, ?_⟩
      rw [dec_apply, if_pos rfl]; omega
    · have : ∃ i, i ≠ z ∧ 1 ≤ m i := by
        by_contra hne
        push Not at hne
        have hs : ∑ i, m i = m z := by
          refine Finset.sum_eq_single z (fun i _ hi => ?_) (by simp)
          have := hne i hi; omega
        rw [deg_eq, hs] at hm
        omega
      obtain ⟨i, hi, hi1⟩ := this
      refine ⟨i, hi1, ?_⟩
      rw [dec_apply, if_neg (Ne.symm hi)]
      exact hI
  · intro hs
    set z : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let m : Mono n := fun i => if i = z then d else 0
    have hdeg : monoDeg m = d - 1 + 1 := by
      rw [deg_eq]
      simp only [m, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      omega
    obtain ⟨j, m', hm', hI, _⟩ := hs m hdeg (by simp [hypersurfaceIdeal, m, z])
    have := le_deg m' z
    have hI' : d ≤ m' z := hI
    omega

/-! ## Part 3 -/

theorem col_iff (d : ℕ) (m : Mono 2) : collinearIdeal d m ↔ (1 ≤ m 2 ∨ d ≤ m 1) := Iff.rfl

theorem thick_iff (m : Mono 2) : thickPoint3Ideal m ↔ 2 ≤ m 1 + m 2 := Iff.rfl

theorem dec0 (m : Mono 2) : dec 0 m 0 = m 0 - 1 ∧ dec 0 m 1 = m 1 ∧ dec 0 m 2 = m 2 := by
  simp [dec_apply]
theorem dec1 (m : Mono 2) : dec 1 m 0 = m 0 ∧ dec 1 m 1 = m 1 - 1 ∧ dec 1 m 2 = m 2 := by
  simp [dec_apply]
theorem dec2 (m : Mono 2) : dec 2 m 0 = m 0 ∧ dec 2 m 1 = m 1 ∧ dec 2 m 2 = m 2 - 1 := by
  simp [dec_apply]

theorem col_hilb (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    HasHilbertValue 2 (collinearIdeal d) k (collinearHilbert d k) := by
  have hc : ∀ a : ℕ, a < collinearHilbert d k ↔ a ≤ k ∧ a < d := by
    intro a; unfold collinearHilbert; split_ifs <;> omega
  refine ⟨fun a => ![k - a, a, 0], ?_, ?_, ?_⟩
  · intro a b h
    have := congrFun h 1
    simp at this
    exact Fin.ext this
  · intro a
    have := (hc a).1 a.2
    rw [deg3, col_iff]
    simp
    omega
  · intro m hm hI
    rw [deg3] at hm
    rw [col_iff] at hI
    refine ⟨⟨m 1, (hc _).2 ⟨by omega, by omega⟩⟩, ?_⟩
    funext i
    fin_cases i <;> simp <;> omega

theorem col_surj (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : d ≤ k) :
    MonoMulSurj 2 (collinearIdeal d) k := by
  refine surj_of _ _ fun m hm hI => ?_
  rw [deg3] at hm
  rw [col_iff] at hI
  by_cases h2 : 2 ≤ m 2
  · refine ⟨2, by omega, ?_⟩
    rw [col_iff]; have := dec2 m; omega
  by_cases h0 : 1 ≤ m 0 ∧ (m 2 = 1 ∨ d ≤ m 1)
  · refine ⟨0, by omega, ?_⟩
    rw [col_iff]; have := dec0 m; omega
  · refine ⟨1, by omega, ?_⟩
    rw [col_iff]; have := dec1 m; omega

theorem col_fail (d : ℕ) (hd : 2 ≤ d) : ¬ MonoMulSurj 2 (collinearIdeal d) (d - 1) := by
  intro hs
  obtain ⟨j, m', hm', hI, heq⟩ := hs ![0, d, 0] (by rw [deg3]; simp; omega)
    (by rw [col_iff]; simp)
  have h2 := le_mulVar j 2 m'
  rw [heq] at h2
  simp at h2
  have := le_deg m' 1
  rw [col_iff] at hI
  omega

theorem thick_hilb (k : ℕ) : HasHilbertValue 2 thickPoint3Ideal k (thick3Hilbert k) := by
  cases k with
  | zero =>
    rw [show thick3Hilbert 0 = 1 from rfl]
    refine ⟨fun _ => ![0, 0, 0], ?_, ?_, ?_⟩
    · intro a b _; exact Subsingleton.elim _ _
    · intro a; rw [deg3, thick_iff]; simp
    · intro m hm _
      rw [deg3] at hm
      refine ⟨0, ?_⟩
      funext i; fin_cases i <;> simp <;> omega
  | succ j =>
    have h3 : thick3Hilbert (j + 1) = 3 := rfl
    rw [h3]
    refine ⟨![![j + 1, 0, 0], ![j, 1, 0], ![j, 0, 1]], ?_, ?_, ?_⟩
    · intro a b h
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      fin_cases a <;> fin_cases b <;> simp at h1 h2 ⊢
    · intro a
      rw [deg3, thick_iff]
      fin_cases a <;> simp <;> omega
    · intro m hm hI
      rw [deg3] at hm
      rw [thick_iff] at hI
      by_cases h1 : m 1 = 1
      · refine ⟨1, ?_⟩
        funext i; fin_cases i <;> simp <;> omega
      by_cases h2 : m 2 = 1
      · refine ⟨2, ?_⟩
        funext i; fin_cases i <;> simp <;> omega
      · refine ⟨0, ?_⟩
        funext i; fin_cases i <;> simp <;> omega

theorem thick_surj (k : ℕ) (hk : 2 ≤ k) : MonoMulSurj 2 thickPoint3Ideal k := by
  refine surj_of _ _ fun m hm hI => ?_
  rw [deg3] at hm
  rw [thick_iff] at hI
  by_cases h0 : 1 ≤ m 0
  · refine ⟨0, h0, ?_⟩
    rw [thick_iff]; have := dec0 m; omega
  by_cases h1 : 1 ≤ m 1
  · refine ⟨1, h1, ?_⟩
    rw [thick_iff]; have := dec1 m; omega
  · refine ⟨2, by omega, ?_⟩
    rw [thick_iff]; have := dec2 m; omega

theorem part3 : ((∀ d : Nat, 2 ≤ d →
        (∀ k : Nat, HasHilbertValue 2 (collinearIdeal d) k (collinearHilbert d k)) ∧
        (∀ k : Nat, d ≤ k → MonoMulSurj 2 (collinearIdeal d) k) ∧
        ¬ MonoMulSurj 2 (collinearIdeal d) (d - 1)) ∧
      ((∀ k : Nat, HasHilbertValue 2 thickPoint3Ideal k (thick3Hilbert k)) ∧
        (∀ k : Nat, 2 ≤ k → thick3Hilbert k = collinearHilbert 3 k) ∧
        collinearHilbert 3 1 < thick3Hilbert 1 ∧
        (∀ k : Nat, 2 ≤ k → MonoMulSurj 2 thickPoint3Ideal k))) := by
  refine ⟨fun d hd => ⟨col_hilb d hd, col_surj d hd, col_fail d hd⟩,
    thick_hilb, ?_, by decide, thick_surj⟩
  intro k hk
  unfold thick3Hilbert collinearHilbert
  split_ifs <;> omega

/-! ## Part 1 -/

instance abACG (G : AbGroup) : AddCommGroup G.Carrier where
  zero := G.zero
  add := G.add
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := fun a => by
    show G.add a G.zero = a
    rw [G.add_comm]; exact G.zero_add a
  add_comm := G.add_comm
  neg_add_cancel := G.add_left_neg
  nsmul := @nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem gz (G : AbGroup) : G.zero = 0 := rfl
theorem gadd (G : AbGroup) (a b : G.Carrier) : G.add a b = a + b := rfl

def toAMH {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier where
  toFun := f.toFun
  map_zero' := by
    have h := f.map_add A.zero A.zero
    rw [gadd, gadd, gz, add_zero] at h
    exact (left_eq_add.mp h)
  map_add' := f.map_add

theorem toAMH_apply {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) : toAMH f x = f.toFun x :=
  rfl

theorem abFinSum_eq (G : AbGroup) : ∀ (n : ℕ) (f : Fin n → G.Carrier), abFinSum G n f = ∑ i, f i
  | 0, f => by simp [abFinSum]; rfl
  | n + 1, f => by
    rw [abFinSum, abFinSum_eq G n, Fin.sum_univ_castSucc]; rfl

theorem step (T : HyperplaneRegularityTower) (i : ℕ) (k : ℤ) (h1 : IsZeroAb (T.H i k))
    (h2 : IsZeroAb (T.HH i (k + 1))) : IsZeroAb (T.H i (k + 1)) := by
  intro b
  obtain ⟨a, rfl⟩ := (T.ex_Hi i k).2 b (h2 _)
  rw [h1 a, ← toAMH_apply, gz, gz, map_zero]

theorem vanish (T : HyperplaneRegularityTower) (m : ℤ) (hreg : IsCMRegular T m)
    (hhyp : ∀ k : Int, m ≤ k → IsCMRegularHyp T k) (i : ℕ) (hi : 1 ≤ i) (k : ℤ)
    (hk : m - (i : Int) ≤ k) : IsZeroAb (T.H i k) := by
  induction k, hk using Int.leInduction with
  | base => exact hreg i hi
  | succ k hk ih =>
    refine step T i k ih ?_
    have := hhyp (k + 1 + i) (by omega) i hi
    rw [show k + 1 + (i : ℤ) - (i : ℤ) = k + 1 by ring] at this
    exact this

theorem part1 : ∀ (T : HyperplaneRegularityTower) (m : Int),
      IsCMRegular T m →
      (∀ k : Int, m ≤ k → IsCMRegularHyp T k) →
      (∀ k : Int, m ≤ k → IsCMRegular T k) ∧
      (∀ (i : Nat), 1 ≤ i → ∀ (k : Int), m - (i : Int) ≤ k → IsZeroAb (T.H i k)) ∧
      (∀ k : Int, m ≤ k → IsSurjHom (hypMulMap T k) → IsSurjHom (fullMulMap T k)) := by
  intro T m hreg hhyp
  have hv := vanish T m hreg hhyp
  refine ⟨fun k hk i hi => hv i hi _ (by omega), hv, ?_⟩
  intro k hk hsurj y
  have hres : ∀ x : (T.HH 0 k).Carrier, ∃ s, (T.res 0 k).toFun s = x := fun x =>
    (T.ex_H0_res k).2 x (hv 1 le_rfl (k - 1) (by omega) _)
  obtain ⟨u, hu⟩ := hsurj ((T.res 0 (k + 1)).toFun y)
  choose s hs using fun j => hres (u j)
  have hu' : ∑ j, (T.mulOtherH j k).toFun (u j) = (T.res 0 (k + 1)).toFun y := by
    rw [← abFinSum_eq]; exact hu
  set z : (T.H 0 (k + 1)).Carrier := y - ∑ j, (T.mulOther j k).toFun (s j) with hz
  have hrz : (T.res 0 (k + 1)).toFun z = (T.HH 0 (k + 1)).zero := by
    rw [gz, ← toAMH_apply, hz, map_sub, map_sum]
    simp only [toAMH_apply, T.res_mulOther, hs, hu']
    exact sub_self _
  obtain ⟨t, ht⟩ := (T.ex_Hi 0 k).2 z hrz
  refine ⟨((t, s) : (T.H 0 k).Carrier × (abFinPow T.numOther (T.H 0 k)).Carrier), ?_⟩
  show (T.H 0 (k + 1)).add ((T.mulH 0 k).toFun t)
      (abFinSum (T.H 0 (k + 1)) T.numOther (fun j => (T.mulOther j k).toFun (s j))) = y
  rw [gadd, abFinSum_eq, ht, hz]
  exact sub_add_cancel _ _

end OMA.X233w2E

theorem OMA.solution : type_of% @OMA.S_mo_215665.main :=
  ⟨OMA.X233w2E.part1, OMA.X233w2E.part2, OMA.X233w2E.part3, OMA.X233w2E.part4⟩
