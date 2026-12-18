import OMAStatements.S_mo_186198
import Mathlib
-- Credit: @pankajarm

namespace OMA.X233w1E

open OMA.S_mo_186198 PowerSeries

abbrev RR := PowerSeries (PowerSeries ℤ)

noncomputable def toR (p : Poly2) : RR := PowerSeries.mk (fun i => PowerSeries.mk (fun j => p i j))

theorem coeff_toR (p : Poly2) (i j : Nat) : coeff j (coeff i (toR p)) = p i j := by
  simp [toR]

theorem toR_inj {p q : Poly2} (h : toR p = toR q) : p = q := by
  funext i j
  rw [← coeff_toR p i j, ← coeff_toR q i j, h]

theorem ext2 {f g : RR} (h : ∀ i j, coeff j (coeff i f) = coeff j (coeff i g)) : f = g := by
  ext i : 1
  ext j : 1
  exact h i j

theorem intSum_eq : ∀ (n : Nat) (f : Nat → Int), intSum n f = ∑ t ∈ Finset.range n, f t
  | 0, f => by simp [intSum]
  | n + 1, f => by rw [intSum, intSum_eq n f, Finset.sum_range_succ]

theorem toR_mul (p q : Poly2) : toR (polyMul p q) = toR p * toR q := by
  apply ext2
  intro i j
  rw [coeff_toR, coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold polyMul
  rw [intSum_eq]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, intSum_eq]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [coeff_toR, coeff_toR]

theorem toR_add (p q : Poly2) : toR (polyAdd p q) = toR p + toR q := by
  apply ext2; intro i j; simp [coeff_toR, polyAdd]

theorem toR_neg (p : Poly2) : toR (polyNeg p) = - toR p := by
  apply ext2; intro i j; simp [coeff_toR, polyNeg]

theorem toR_zero : toR polyZero = 0 := by
  apply ext2; intro i j; simp [coeff_toR, polyZero]

theorem toR_one : toR polyOne = 1 := by
  apply ext2; intro i j
  rw [coeff_toR, coeff_one]
  unfold polyOne
  by_cases hi : i = 0
  · subst hi; simp [coeff_one]
  · simp [hi]

theorem toR_X : toR polyX = X := by
  apply ext2; intro i j
  rw [coeff_toR, coeff_X]
  unfold polyX
  by_cases hi : i = 1
  · subst hi; simp [coeff_one]
  · simp [hi]

theorem toR_Y : toR polyY = C (X : PowerSeries ℤ) := by
  apply ext2; intro i j
  rw [coeff_toR, coeff_C]
  unfold polyY
  by_cases hi : i = 0
  · subst hi; simp [coeff_X]
  · simp [hi]

theorem toR_mulX (a : Nat) (p : Poly2) : toR (mulXpow a p) = X ^ a * toR p := by
  apply ext2; intro i j
  rw [coeff_toR, coeff_X_pow_mul']
  unfold mulXpow
  split_ifs
  · rw [coeff_toR]
  · simp

theorem toR_mulY (b : Nat) (p : Poly2) : toR (mulYpow b p) = C ((X : PowerSeries ℤ) ^ b) * toR p := by
  apply ext2; intro i j
  rw [coeff_toR, coeff_C_mul, coeff_X_pow_mul']
  unfold mulYpow
  split_ifs
  · rw [coeff_toR]
  · rfl

theorem toR_sumRange : ∀ (n : Nat) (f : Nat → Poly2),
    toR (polySumRange n f) = ∑ t ∈ Finset.range n, toR (f t)
  | 0, f => by simp [polySumRange, toR_zero]
  | n + 1, f => by rw [polySumRange, toR_add, toR_sumRange n f, Finset.sum_range_succ]

theorem toR_matMul {m k n : Nat} (A : Fin m → Fin k → Poly2) (B : Fin k → Fin n → Poly2)
    (i : Fin m) (j : Fin n) :
    toR (polyMatMul A B i j) = ∑ t : Fin k, toR (A i t) * toR (B t j) := by
  unfold polyMatMul
  rw [toR_sumRange]
  rw [← Fin.sum_univ_eq_sum_range (fun t => toR (if ht : t < k then polyMul (A i ⟨t, ht⟩) (B ⟨t, ht⟩ j) else polyZero)) k]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [dif_pos t.isLt, toR_mul]

theorem mulX_inj {a : Nat} {f g : Poly2} (h : mulXpow a f = mulXpow a g) : f = g := by
  funext i j
  have := congrFun (congrFun h (i + a)) j
  simpa [mulXpow] using this

def liftX (a : Nat) (p : Poly2) : Poly2 := fun i j => p (i + a) j

theorem hartogs (p q : Poly2) (a b : Nat) (hp : IsPoly2 p) (h : mulYpow b p = mulXpow a q) :
    IsPoly2 (liftX a p) ∧ mulXpow a (liftX a p) = p ∧ mulYpow b (liftX a p) = q := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hp
    refine ⟨d, fun i j hij => hd _ _ (by omega)⟩
  · funext i j
    unfold mulXpow liftX
    split_ifs with hai
    · rw [Nat.sub_add_cancel hai]
    · have := congrFun (congrFun h i) (j + b)
      simp only [mulYpow, mulXpow, if_neg hai] at this
      simp at this
      exact this.symm
  · funext i j
    have := congrFun (congrFun h (i + a)) j
    unfold mulYpow liftX
    simp only [mulYpow, mulXpow] at this
    split_ifs with hbj
    · rw [if_pos hbj, if_pos (by omega)] at this
      rw [this]; simp
    · rw [if_neg hbj, if_pos (by omega)] at this
      rw [this]; simp

theorem part1 (p q : Poly2) (a b : Nat) (hp : IsPoly2 p) (_hq : IsPoly2 q)
    (h : mulYpow b p = mulXpow a q) :
    ∃ h : Poly2, IsPoly2 h ∧ mulXpow a h = p ∧ mulYpow b h = q ∧
        ∀ h' : Poly2, mulXpow a h' = p → mulYpow b h' = q → h' = h := by
  obtain ⟨h1, h2, h3⟩ := hartogs p q a b hp h
  refine ⟨liftX a p, h1, h2, h3, fun h' e1 _ => mulX_inj (e1.trans h2.symm)⟩

theorem part2 (r : Nat) (B : GluedBundle r) :
      ∃ (H Hinv : Fin r → Fin r → Poly2),
        (∀ i j, IsPoly2 (H i j) ∧ IsPoly2 (Hinv i j)) ∧
        (∀ i j, mulXpow B.ax (H i j) = B.Gx i j ∧ mulYpow B.by_ (H i j) = B.Gy i j) ∧
        (∀ i j, mulXpow B.invAx (Hinv i j) = B.invGx i j ∧ mulYpow B.invBy (Hinv i j) = B.invGy i j) ∧
        polyMatMul H Hinv = polyMatId r ∧
        polyMatMul Hinv H = polyMatId r := by
  have hH := fun i j => hartogs (B.Gx i j) (B.Gy i j) B.ax B.by_ (B.Gx_poly i j) (B.agree i j)
  have hK := fun i j => hartogs (B.invGx i j) (B.invGy i j) B.invAx B.invBy (B.invGx_poly i j)
    (B.invAgree i j)
  let H : Fin r → Fin r → Poly2 := fun i j => liftX B.ax (B.Gx i j)
  let K : Fin r → Fin r → Poly2 := fun i j => liftX B.invAx (B.invGx i j)
  have hG : ∀ i j, toR (B.Gx i j) = X ^ B.ax * toR (H i j) := fun i j => by
    rw [← toR_mulX, (hH i j).2.1]
  have hGi : ∀ i j, toR (B.invGx i j) = X ^ B.invAx * toR (K i j) := fun i j => by
    rw [← toR_mulX, (hK i j).2.1]
  refine ⟨H, K, fun i j => ⟨(hH i j).1, (hK i j).1⟩, fun i j => (hH i j).2,
    fun i j => (hK i j).2, ?_, ?_⟩
  · funext i j
    have hm := congrArg toR (congrFun (congrFun B.mulInv i) j)
    rw [toR_matMul, toR_mulX] at hm
    have key : X ^ (B.ax + B.invAx) * toR (polyMatMul H K i j) =
        X ^ (B.ax + B.invAx) * toR (polyMatId r i j) := by
      rw [← hm, toR_matMul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [hG, hGi]; ring
    exact toR_inj (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) key)
  · funext i j
    have hm := congrArg toR (congrFun (congrFun B.invMul i) j)
    rw [toR_matMul, toR_mulX] at hm
    have key : X ^ (B.invAx + B.ax) * toR (polyMatMul K H i j) =
        X ^ (B.invAx + B.ax) * toR (polyMatId r i j) := by
      rw [← hm, toR_matMul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [hG, hGi]; ring
    exact toR_inj (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) key)

theorem d_eq {L : Nat} (F : StrictlyPerfectComplex L) : F.d0 = F.d1 := by
  funext k i j
  obtain ⟨a, ha⟩ := F.glue k i j
  exact mulX_inj ha

theorem fib_eq {L : Nat} (F : StrictlyPerfectComplex L) : fiberAt0_1 F = fiberAt0_2 F := by
  unfold fiberAt0_1 fiberAt0_2
  rw [d_eq F]

theorem part3 (L : Nat) (F : StrictlyPerfectComplex L) :
      F.d0 = F.d1 ∧
      fiberAt0_1 F = fiberAt0_2 F ∧
      ∀ {α : Type} (Φ : (∀ k : Fin L, Fin (F.rk k.succ) → Fin (F.rk k.castSucc) → Int) → α),
        Φ (fiberAt0_1 F) = Φ (fiberAt0_2 F) :=
  ⟨d_eq F, fib_eq F, fun Φ => by rw [fib_eq F]⟩

theorem part4 :
    (polyMatMul koszulD1 koszulD2 = (fun _ _ => polyZero) ∧
      polyMatMul koszulD1 koszulHx0 = (fun i j => mulXpow 1 (polyMatId 1 i j)) ∧
      (fun i j => polyAdd (polyMatMul koszulHx0 koszulD1 i j) (polyMatMul koszulD2 koszulHx1 i j)) =
        (fun i j => mulXpow 1 (polyMatId 2 i j)) ∧
      polyMatMul koszulHx1 koszulD2 = (fun i j => mulXpow 1 (polyMatId 1 i j)) ∧
      polyMatMul koszulD1 koszulHy0 = (fun i j => mulYpow 1 (polyMatId 1 i j)) ∧
      (fun i j => polyAdd (polyMatMul koszulHy0 koszulD1 i j) (polyMatMul koszulD2 koszulHy1 i j)) =
        (fun i j => mulYpow 1 (polyMatId 2 i j)) ∧
      polyMatMul koszulHy1 koszulD2 = (fun i j => mulYpow 1 (polyMatId 1 i j)) ∧
      (∀ i j, eval0 (koszulD2 i j) = 0) ∧
      (∀ i j, eval0 (koszulD1 i j) = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro i j; fin_cases i <;> fin_cases j <;> simp [eval0, koszulD1, koszulD2, polyNeg, polyX, polyY])
    | (funext i j; fin_cases i <;> fin_cases j <;> apply toR_inj <;>
        simp [toR_matMul, Fin.sum_univ_two, koszulD1, koszulD2, koszulHx0, koszulHx1, koszulHy0,
          koszulHy1, toR_X, toR_Y, toR_neg, toR_one, toR_zero, toR_mulX, toR_mulY, toR_add,
          polyMatId] <;> ring)

def kosE : Nat → Nat → Nat → Poly2
  | 0, i, _ => if i = 0 then polyNeg polyY else polyX
  | _ + 1, _, j => if j = 0 then polyX else polyY

theorem eval0_kosE (k i j : Nat) : eval0 (kosE k i j) = 0 := by
  cases k <;> simp only [kosE] <;> split_ifs <;> simp [eval0, polyNeg, polyX, polyY]

def kosF : StrictlyPerfectComplex 2 where
  rk := fun k => if k.val = 1 then 2 else 1
  d0 := fun k i j => kosE k.val i.val j.val
  d1 := fun k i j => kosE k.val i.val j.val
  glue := fun _ _ _ => ⟨0, rfl⟩
  comp0 := by
    intro k hk i j
    have hk0 : k = 0 := Fin.ext (by simp; omega)
    subst hk0
    have hi : i.val = 0 := by have : i.val < 1 := i.isLt; omega
    have hj : j.val = 0 := by have : j.val < 1 := j.isLt; omega
    apply toR_inj
    rw [toR_matMul, toR_zero]
    show ∑ t : Fin 2, toR (kosE 1 i.val t.val) * toR (kosE 0 t.val j.val) = 0
    rw [Fin.sum_univ_two]
    simp [kosE, hi, hj, toR_neg, toR_X, toR_Y]
    ring
  comp1 := by
    intro k hk i j
    have hk0 : k = 0 := Fin.ext (by simp; omega)
    subst hk0
    have hi : i.val = 0 := by have : i.val < 1 := i.isLt; omega
    have hj : j.val = 0 := by have : j.val < 1 := j.isLt; omega
    apply toR_inj
    rw [toR_matMul, toR_zero]
    show ∑ t : Fin 2, toR (kosE 1 i.val t.val) * toR (kosE 0 t.val j.val) = 0
    rw [Fin.sum_univ_two]
    simp [kosE, hi, hj, toR_neg, toR_X, toR_Y]
    ring

theorem realize_eq (matRank : ∀ {m n : Nat}, (Fin m → Fin n → Int) → Nat)
    (b1 b2 : Nat × Nat × Nat) (h : RealizesFiberBetti matRank b1 b2) : b1 = b2 := by
  obtain ⟨F, h1, h2⟩ := h
  rw [fib_eq F] at h1
  rw [← h1, ← h2]

theorem part5 (matRank : ∀ {m n : Nat}, (Fin m → Fin n → Int) → Nat)
    (hz : ∀ {m n : Nat} (M : Fin m → Fin n → Int), (∀ i j, M i j = 0) → matRank M = 0) :
      ((1 : Int) - 2 + 1 = (0 : Int) - 0 + 0) ∧
      ¬ RealizesFiberBetti matRank (1, 2, 1) (0, 0, 0) ∧
      RealizesFiberBetti matRank (1, 2, 1) (1, 2, 1) ∧
      ¬ RealizesFiberBetti matRank (2, 4, 2) (0, 0, 0) ∧
      (1 + 1, 2 + 2, 1 + 1) = (2 + 0, 4 + 0, 2 + 0) := by
  refine ⟨by norm_num, fun h => ?_, ?_, fun h => ?_, rfl⟩
  · have := realize_eq matRank _ _ h
    simp at this
  · refine ⟨kosF, ?_, ?_⟩
    · beta_reduce
      rw [hz (fiberAt0_1 kosF _) (fun i j => eval0_kosE _ _ _),
        hz (fiberAt0_1 kosF _) (fun i j => eval0_kosE _ _ _)]
      rfl
    · beta_reduce
      rw [hz (fiberAt0_2 kosF _) (fun i j => eval0_kosE _ _ _),
        hz (fiberAt0_2 kosF _) (fun i j => eval0_kosE _ _ _)]
      rfl
  · have := realize_eq matRank _ _ h
    simp at this

end OMA.X233w1E

open OMA.S_mo_186198 OMA.X233w1E in
theorem OMA.solution : type_of% @OMA.S_mo_186198.main :=
  ⟨part1, part2, part3, part4, part5⟩
