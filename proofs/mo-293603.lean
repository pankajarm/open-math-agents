import OMAStatements.S_mo_293603
import Mathlib
-- Credit: @pankajarm

namespace X211w2C
open OMA.S_mo_293603

theorem faceMul_apply {A : Type*} [Mul A] {n : Nat} (i : Fin n) (a : Fin (n + 1) → A) (k : Fin n) :
    faceMul i a k = if k.1 < i.1 then a ⟨k.1, by omega⟩
      else if k.1 = i.1 then a ⟨i.1, by omega⟩ * a ⟨i.1 + 1, by omega⟩
      else a ⟨k.1 + 1, by omega⟩ := by
  unfold faceMul; split_ifs <;> rfl

theorem faceFace {A : Type*} [Semigroup A] (m : Nat) (b : Fin (m + 3) → A) (i : Nat) (j : Nat)
    (hi : i < m + 1) (hj : j < m + 2) (hij : i < j) :
    faceMul (⟨i, hi⟩ : Fin (m + 1)) (faceMul (⟨j, hj⟩ : Fin (m + 2)) b) =
      faceMul (⟨j - 1, by omega⟩ : Fin (m + 1)) (faceMul (⟨i, by omega⟩ : Fin (m + 2)) b) := by
  funext k
  obtain ⟨k, hk⟩ := k
  let B : Nat → A := fun t => if h : t < m + 3 then b ⟨t, h⟩ else b 0
  have hB : ∀ t (h : t < m + 3), b ⟨t, h⟩ = B t := fun t h => by simp [B, h]
  simp only [faceMul_apply, hB]
  clear_value B
  have hBc : ∀ s t, s = t → B s = B t := fun s t h => by rw [h]
  split_ifs <;> first
    | rfl
    | omega
    | (apply hBc; omega)
    | (simp only [mul_assoc]; congr 1 <;> apply hBc <;> omega)
    | (simp only [mul_assoc]; congr 1; apply hBc; omega; congr 1 <;> apply hBc <;> omega)
    | (congr 1 <;> apply hBc <;> omega)
    | (simp only [mul_assoc]; congr 1; congr 1 <;> apply hBc <;> omega)

def sig (m : Nat) (p : Fin (m + 2) × Fin (m + 1)) : Fin (m + 2) × Fin (m + 1) :=
  if h : p.2.1 < p.1.1 then (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)
  else (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1, by omega⟩)

theorem sig_sig (m : Nat) (p : Fin (m + 2) × Fin (m + 1)) : sig m (sig m p) = p := by
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := p
  unfold sig
  by_cases h : i < j
  · rw [dif_pos (show (⟨i, hi⟩ : Fin (m + 1)).1 < (⟨j, hj⟩ : Fin (m + 2)).1 from h)]
    rw [dif_neg (show ¬ (⟨j - 1, by omega⟩ : Fin (m + 1)).1 < (⟨i, by omega⟩ : Fin (m + 2)).1 by
      simp only; omega)]
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true, true_and]; omega
  · rw [dif_neg (show ¬ (⟨i, hi⟩ : Fin (m + 1)).1 < (⟨j, hj⟩ : Fin (m + 2)).1 from h)]
    rw [dif_pos (show (⟨j, by omega⟩ : Fin (m + 1)).1 < (⟨i + 1, by omega⟩ : Fin (m + 2)).1 by
      simp only; omega)]
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true, true_and]; omega

theorem signCancel0 {A : Type*} [AddCommGroup A] (x : A) (a b c d : Nat) (h : a + b + 1 = c + d) :
    (-1 : Int) ^ a • (-1 : Int) ^ b • x + (-1 : Int) ^ c • (-1 : Int) ^ d • x = 0 := by
  rw [smul_smul, smul_smul, ← pow_add, ← pow_add, ← h, pow_succ, mul_neg_one, neg_smul,
    add_neg_cancel]

theorem signCancel {A : Type*} [AddCommGroup A] (x : A) (a b c d : Nat)
    (h : a + b + 1 = c + d ∨ a + b = c + d + 1) :
    (-1 : Int) ^ a • (-1 : Int) ^ b • x + (-1 : Int) ^ c • (-1 : Int) ^ d • x = 0 := by
  rcases h with h | h
  · exact signCancel0 x a b c d h
  · rw [add_comm]; exact signCancel0 x c d a b h.symm

theorem dsq {A : Type*} [Ring A] (m : Nat) (G : (Fin (m + 1) → A) → A) (b : Fin (m + 3) → A) :
    ∑ j : Fin (m + 2), (-1 : Int) ^ j.1 • ∑ i : Fin (m + 1),
      (-1 : Int) ^ i.1 • G (faceMul i (faceMul j b)) = 0 := by
  simp only [Finset.smul_sum]
  rw [← Finset.sum_product' (f := fun (j : Fin (m + 2)) (i : Fin (m + 1)) =>
    (-1 : Int) ^ j.1 • (-1 : Int) ^ i.1 • G (faceMul i (faceMul j b)))]
  refine Finset.sum_involution (fun p _ => sig m p) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun p _ => sig_sig m p)
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _
    unfold sig
    by_cases h : i < j
    · simp only [h, dif_pos]
      have := faceFace m b i j hi hj h
      try simp only at this ⊢
      rw [this]
      apply signCancel; omega
    · simp only [h, dif_neg, not_false_eq_true]
      have := faceFace m b j (i + 1) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at this ⊢
      rw [← this]
      apply signCancel; omega
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _ _
    unfold sig
    by_cases h : i < j
    · simp only [h, dif_pos, ne_eq, Prod.mk.injEq, Fin.mk.injEq]; omega
    · simp only [h, dif_neg, not_false_eq_true, ne_eq, Prod.mk.injEq, Fin.mk.injEq]; omega

def extC {A : Type*} [Ring A] {n : Nat} (f : (Fin n → A) → A) (b : Fin (n + 2) → A) : A :=
  b 0 * f (fun t => b t.castSucc.succ) * b (Fin.last (n + 1))

theorem fm_eq {A : Type*} [Mul A] {n : Nat} (i : Fin n) (a : Fin (n + 1) → A) (k : Fin n)
    (r : A) (h1 : k.1 < i.1 → a ⟨k.1, by omega⟩ = r)
    (h2 : k.1 = i.1 → a ⟨i.1, by omega⟩ * a ⟨i.1 + 1, by omega⟩ = r)
    (h3 : i.1 < k.1 → a ⟨k.1 + 1, by omega⟩ = r) : faceMul i a k = r := by
  rw [faceMul_apply]
  split_ifs with h h'
  · exact h1 h
  · exact h2 h'
  · exact h3 (by omega)

theorem extD {A : Type*} [Ring A] (n : Nat) (f : (Fin n → A) → A) (b : Fin (n + 3) → A) :
    extC (hochschildDiff n f) b = ∑ i : Fin (n + 2), (-1 : Int) ^ i.1 • extC f (faceMul i b) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have T0 : (-1 : Int) ^ (0 : Fin (n + 2)).1 • extC f (faceMul 0 b) =
      b 0 * (b 1 * f (fun t => b ⟨t.1 + 2, by omega⟩)) * b (Fin.last (n + 2)) := by
    simp only [extC, Fin.val_zero, pow_zero, one_smul]
    rw [fm_eq 0 b 0 (b 0 * b 1) (by simp) (fun _ => rfl) (by simp),
      fm_eq 0 b (Fin.last _) (b (Fin.last (n + 2))) (by simp) (by simp) (fun _ => rfl)]
    have : (fun t : Fin n => faceMul 0 b t.castSucc.succ) = (fun t => b ⟨t.1 + 2, by omega⟩) := by
      funext t
      exact fm_eq _ _ _ _ (by simp) (by simp) (fun _ => rfl)
    rw [this, mul_assoc (b 0)]
  have TL : (-1 : Int) ^ (Fin.last n).succ.1 • extC f (faceMul (Fin.last n).succ b) =
      b 0 * ((-1 : Int) ^ (n + 1) • (f (fun t => b ⟨t.1 + 1, by omega⟩) *
        b ⟨n + 1, by omega⟩)) * b (Fin.last (n + 2)) := by
    simp only [extC, mul_smul_comm, smul_mul_assoc, Fin.val_succ, Fin.val_last]
    congr 1
    rw [fm_eq _ b 0 (b 0) (fun _ => rfl) (by simp) (by simp),
      fm_eq _ b (Fin.last _) (b ⟨n + 1, by omega⟩ * b (Fin.last (n + 2))) (by simp)
        (fun _ => rfl) (by simp)]
    have : (fun t : Fin n => faceMul (Fin.last n).succ b t.castSucc.succ) =
        (fun t => b ⟨t.1 + 1, by omega⟩) := by
      funext t
      exact fm_eq _ _ _ _ (fun _ => rfl) (by intros; simp_all <;> omega) (by intros; simp_all <;> omega)
    rw [this, mul_assoc, mul_assoc, mul_assoc]
  have TM : ∀ i : Fin n, (-1 : Int) ^ i.castSucc.succ.1 • extC f (faceMul i.castSucc.succ b) =
      b 0 * ((-1 : Int) ^ (i.1 + 1) • f (faceMul i (fun t : Fin (n + 1) => b t.castSucc.succ))) *
        b (Fin.last (n + 2)) := by
    intro i
    simp only [extC, mul_smul_comm, smul_mul_assoc, Fin.val_succ, Fin.val_castSucc]
    congr 1
    rw [fm_eq _ b 0 (b 0) (fun _ => rfl) (by simp) (by simp),
      fm_eq _ b (Fin.last _) (b (Fin.last (n + 2))) (by intros; simp_all <;> omega) (by intros; simp_all <;> omega)
        (fun _ => rfl)]
    have : (fun t : Fin n => faceMul i.castSucc.succ b t.castSucc.succ) =
        faceMul i (fun t : Fin (n + 1) => b t.castSucc.succ) := by
      funext t
      conv_rhs => rw [faceMul_apply]
      split_ifs with h h'
      · exact fm_eq _ _ _ _ (fun _ => rfl) (by intros; simp_all <;> omega)
          (by intros; simp_all <;> omega)
      · refine fm_eq _ _ _ _ (by intros; simp_all <;> omega) (fun _ => ?_)
          (by intros; simp_all <;> omega)
        have ht : t = i := Fin.ext h'
        subst ht; rfl
      · exact fm_eq _ _ _ _ (by intros; simp_all <;> omega) (by intros; simp_all <;> omega)
          (fun _ => rfl)
    simp only [this, mul_assoc]
  rw [T0, TL, Finset.sum_congr rfl (fun i _ => TM i)]
  simp only [hochschildDiff, extC, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  rw [add_assoc]
  rfl

theorem part1 (A : Type) [Ring A] (n : Nat) (f : (Fin n → A) → A) :
    hochschildDiff (n + 1) (hochschildDiff n f) = 0 := by
  funext a
  let b : Fin (n + 4) → A := Fin.cons 1 (Fin.snoc a 1)
  have hb : hochschildDiff (n + 1) (hochschildDiff n f) a =
      extC (hochschildDiff (n + 1) (hochschildDiff n f)) b := by
    simp only [extC, b]
    simp
  rw [hb, extD]
  simp only [extD]
  rw [Pi.zero_apply]
  have := dsq (n + 1) (extC f) b
  rw [← this]

theorem hd0 {A : Type} [Ring A] (f : (Fin 0 → A) → A) (a : Fin 1 → A) :
    hochschildDiff 0 f a = a 0 * f Fin.elim0 - f Fin.elim0 * a 0 := by
  have e : ∀ g : Fin 0 → A, g = Fin.elim0 := fun g => funext (fun i => Fin.elim0 i)
  simp only [hochschildDiff, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [e (fun j => a j.succ), e (fun j => a j.castSucc)]
  simp [sub_eq_add_neg]

theorem hd1 {A : Type} [Ring A] (f : (Fin 1 → A) → A) (a : Fin 2 → A) :
    hochschildDiff 1 f a = a 0 * f (fun _ => a 1) - f (fun _ => a 0 * a 1) + f (fun _ => a 0) * a 1 := by
  simp only [hochschildDiff, Fin.sum_univ_one]
  have e1 : (fun j : Fin 1 => a j.succ) = fun _ => a 1 := by funext j; fin_cases j; rfl
  have e2 : (fun j : Fin 1 => a j.castSucc) = fun _ => a 0 := by funext j; fin_cases j; rfl
  have e3 : faceMul (0 : Fin 1) a = fun _ => a 0 * a 1 := by
    funext j; fin_cases j; rfl
  rw [e1, e2, e3]
  simp [sub_eq_add_neg]

theorem part2 :
    (∀ (A : Type) [Ring A] (f : (Fin 0 → A) → A),
        hochschildDiff 0 f = 0 ↔ ∀ a : A, a * f Fin.elim0 = f Fin.elim0 * a) ∧
    (∀ (A : Type) [Ring A] (f : (Fin 1 → A) → A),
        (hochschildDiff 1 f = 0 ↔
          ∀ a b : A, f (fun _ => a * b) = a * f (fun _ => b) + f (fun _ => a) * b) ∧
        ((∃ g : (Fin 0 → A) → A, hochschildDiff 0 g = f) ↔
          ∃ z : A, ∀ a : A, f (fun _ => a) = a * z - z * a)) := by
  refine ⟨fun A _ f => ?_, fun A _ f => ⟨?_, ?_⟩⟩
  · constructor
    · intro h a
      have := congrFun h (fun _ => a)
      rw [hd0] at this
      exact sub_eq_zero.mp this
    · intro h
      funext a
      rw [hd0, Pi.zero_apply, h, sub_self]
  · constructor
    · intro h x y
      have := congrFun h ![x, y]
      rw [hd1] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at this
      rw [← sub_eq_zero, ← neg_eq_zero, ← this]; abel
    · intro h
      funext a
      rw [hd1, Pi.zero_apply, h]; abel
  · have e : ∀ g : Fin 1 → A, g = fun _ => g 0 := fun g => by funext j; fin_cases j; rfl
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g Fin.elim0, fun a => by rw [hd0]⟩
    · rintro ⟨z, hz⟩
      refine ⟨fun _ => z, ?_⟩
      funext a
      rw [hd0, e a, hz]

theorem part3 (A : Type) [Ring A] (η : NatEndIdMod A) :
    ∃! z : A, (∀ a : A, a * z = z * a) ∧
      ∀ (M : Type) [AddCommGroup M] [Module A M] (m : M), η.app M m = z • m := by
  have hall : ∀ (M : Type) [AddCommGroup M] [Module A M] (m : M), η.app M m = η.app A 1 • m := by
    intro M _ _ m
    have := η.natural A M (LinearMap.toSpanSingleton A M m) 1
    simp only [LinearMap.toSpanSingleton_apply, one_smul] at this
    exact this
  refine ⟨η.app A 1, ⟨fun a => ?_, hall⟩, ?_⟩
  · let g : A →ₗ[A] A :=
      { toFun := fun r => r * a
        map_add' := fun x y => add_mul x y a
        map_smul' := fun c x => by simp [mul_assoc] }
    have h1 := η.natural A A g 1
    have h2 := (η.app A).map_smul a 1
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, one_mul] at h1
    rw [smul_eq_mul, smul_eq_mul, mul_one, h1] at h2
    exact h2.symm
  · rintro y ⟨_, hy⟩
    have := hy A 1
    rw [smul_eq_mul, mul_one] at this
    exact this.symm

abbrev cx (A : Type) [Ring A] (P : Nat → Bool) (hP : ∀ k, ¬ (P k = true ∧ P (k + 1) = true)) :
    NonnegChainComplex A where
  obj _ := A
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d k := if P k then LinearMap.id else 0
  d_comp_d n x := by
    have := hP n
    by_cases h1 : P n = true <;> by_cases h2 : P (n + 1) = true
    · exact absurd ⟨h1, h2⟩ this
    · simp [h2]; rfl
    · simp [h1]; rfl
    · simp [h2]; rfl

theorem cx_d (A : Type) [Ring A] (P : Nat → Bool) (hP : ∀ k, ¬ (P k = true ∧ P (k + 1) = true))
    (k : Nat) (x : A) : (cx A P hP).d k x = if P k then x else 0 := by
  by_cases h : P k = true <;> simp [cx, h] <;> rfl

def selMap (A : Type) [Ring A] (P Q : Nat → Bool) (hP : ∀ k, ¬ (P k = true ∧ P (k + 1) = true))
    (hQ : ∀ k, ¬ (Q k = true ∧ Q (k + 1) = true)) (m : Nat) (h1 : P m = false)
    (h2 : ∀ k, k + 1 = m → Q k = false) : ChainMap (cx A P hP) (cx A Q hQ) where
  f k := if k = m then LinearMap.id else 0
  comm k x := by
    rw [cx_d, cx_d]
    by_cases hk : k = m
    · subst hk; simp [h1]
    · by_cases hk1 : k + 1 = m
      · simp [hk, hk1, h2 k hk1]
      · simp [hk, hk1]

theorem natSel (A : Type) [Ring A] (Θ : NatEndIdCh A) (P Q : Nat → Bool)
    (hP : ∀ k, ¬ (P k = true ∧ P (k + 1) = true))
    (hQ : ∀ k, ¬ (Q k = true ∧ Q (k + 1) = true)) (m : Nat) (h1 : P m = false)
    (h2 : ∀ k, k + 1 = m → Q k = false) (a : A) :
    (Θ.app (cx A Q hQ)).f m a = (Θ.app (cx A P hP)).f m a := by
  have := Θ.natural _ _ (selMap A P Q hP hQ m h1 h2) m a
  simp only [selMap, if_pos rfl] at this
  exact this

abbrev Kc (A : Type) [Ring A] : NonnegChainComplex A := cx A (fun _ => false) (by simp)

abbrev Yc (A : Type) [Ring A] (n : Nat) : NonnegChainComplex A :=
  cx A (fun k => decide (k + 1 = n)) (by intro k; simp; omega)

theorem cconst (A : Type) [Ring A] (Θ : NatEndIdCh A) (k : Nat) (a : A) :
    (Θ.app (Kc A)).f (k + 1) a = (Θ.app (Kc A)).f k a := by
  have e1 : (Θ.app (Yc A (k + 1))).f k a = (Θ.app (Kc A)).f k a :=
    natSel A Θ (fun _ => false) _ (by simp) _ k rfl (by intro j hj; simp; omega) a
  have e2 : (Θ.app (Kc A)).f (k + 1) a = (Θ.app (Yc A (k + 1))).f (k + 1) a :=
    natSel A Θ _ (fun _ => false) _ (by simp) (k + 1) (by simp) (by intro j hj; rfl) a
  have e3 := (Θ.app (Yc A (k + 1))).comm k a
  have hd : (Yc A (k + 1)).d k = LinearMap.id := by simp [Yc, cx]
  rw [hd] at e3
  simp only [LinearMap.id_apply] at e3
  rw [e2, ← e1, e3]

theorem cconst0 (A : Type) [Ring A] (Θ : NatEndIdCh A) (k : Nat) (a : A) :
    (Θ.app (Kc A)).f k a = (Θ.app (Kc A)).f 0 a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cconst, ih]

def eVec {A : Type} [Ring A] (X : NonnegChainComplex A) (n : Nat) (x : X.obj n) (k : Nat) : X.obj k :=
  if h : k = n then cast (congrArg X.obj h.symm) x
  else if h' : k + 1 = n then X.d k (cast (congrArg X.obj h'.symm) x) else 0

theorem eVec_self {A : Type} [Ring A] (X : NonnegChainComplex A) (n : Nat) (x : X.obj n) :
    eVec X n x n = x := by
  simp [eVec]

def toX {A : Type} [Ring A] (X : NonnegChainComplex A) (n : Nat) (x : X.obj n) :
    ChainMap (Yc A n) X where
  f k := LinearMap.toSpanSingleton A (X.obj k) (eVec X n x k)
  comm k y := by
    simp only [LinearMap.toSpanSingleton_apply]
    rw [LinearMap.map_smul]
    by_cases h1 : k + 1 = n
    · subst h1
      simp [eVec]
    · rw [if_neg (by simpa using h1), LinearMap.zero_apply, zero_smul]
      by_cases h2 : k + 2 = n
      · subst h2
        have : eVec X (k + 2) x (k + 1) = X.d (k + 1) x := by simp [eVec]
        rw [this, X.d_comp_d]
        exact (smul_zero y).symm
      · have : eVec X n x (k + 1) = 0 := by
          unfold eVec; rw [dif_neg h1, dif_neg (by omega)]
        rw [this, map_zero, smul_zero]

theorem part4 (A : Type) [Ring A] (Θ : NatEndIdCh A) :
    ∃! z : A, (∀ a : A, a * z = z * a) ∧
      ∀ (X : NonnegChainComplex A) (n : Nat) (x : X.obj n), (Θ.app X).f n x = z • x := by
  set z := (Θ.app (Kc A)).f 0 1 with hz
  have hlin : ∀ k (b : A), (Θ.app (Kc A)).f k b = b * z := by
    intro k b
    rw [cconst0]
    have := ((Θ.app (Kc A)).f 0).map_smul b 1
    rw [smul_eq_mul, mul_one] at this
    rw [this]; rfl
  have hall : ∀ (X : NonnegChainComplex A) (n : Nat) (x : X.obj n), (Θ.app X).f n x = z • x := by
    intro X n x
    have h1 := Θ.natural _ _ (toX X n x) n 1
    have h2 : (toX X n x).f n 1 = x := by simp [toX, eVec_self]
    rw [h2] at h1
    rw [h1]
    have h3 : (Θ.app (Yc A n)).f n 1 = (Θ.app (Kc A)).f n 1 :=
      (natSel A Θ (fun k => decide (k + 1 = n)) (fun _ => false) _ (by simp) n (by simp)
        (by intro j hj; rfl) 1).symm
    rw [h3, hlin, one_mul]
    simp [toX, eVec_self]
  refine ⟨z, ⟨fun a => ?_, hall⟩, ?_⟩
  · let g : ChainMap (Kc A) (Kc A) :=
      { f := fun _ =>
          { toFun := fun r => r * a
            map_add' := fun x y => add_mul x y a
            map_smul' := fun c x => by simp [mul_assoc] }
        comm := by intro k x; simp [Kc, cx] }
    have h1 := Θ.natural _ _ g 0 1
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, one_mul] at h1
    rw [hlin, hlin, one_mul] at h1
    exact h1
  · rintro y ⟨_, hy⟩
    have := hy (Kc A) 0 1
    rw [hlin, one_mul] at this
    rw [this, smul_eq_mul, mul_one]

theorem scalarOfCentral (k : Type) [CommRing k] (z : Matrix (Fin 2) (Fin 2) k)
    (hz : ∀ a : Matrix (Fin 2) (Fin 2) k, a * z = z * a) : z = z 0 0 • (1 : Matrix (Fin 2) (Fin 2) k) := by
  have h1 := hz (Matrix.of ![![0, 1], ![0, 0]])
  have h2 := hz (Matrix.of ![![0, 0], ![1, 0]])
  have a1 := congrFun (congrFun h1 0) 0
  have a2 := congrFun (congrFun h1 0) 1
  have a3 := congrFun (congrFun h2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, a1, a2, ← a3]

theorem part5 (k : Type) [CommRing k] (Θ : NatEndIdCh (Matrix (Fin 2) (Fin 2) k)) :
    ∃! c : k,
      ∀ (X : NonnegChainComplex (Matrix (Fin 2) (Fin 2) k)) (n : Nat) (x : X.obj n),
        (Θ.app X).f n x = (c • (1 : Matrix (Fin 2) (Fin 2) k)) • x := by
  obtain ⟨z, ⟨hz, hall⟩, _⟩ := part4 _ Θ
  have hs := scalarOfCentral k z hz
  refine ⟨z 0 0, fun X n x => by rw [hall, ← hs], ?_⟩
  intro c hc
  have e1 := hc (Kc _) 0 1
  rw [hall] at e1
  have e2 : z = c • (1 : Matrix (Fin 2) (Fin 2) k) := by
    have := e1; simp only [smul_eq_mul, mul_one] at this; exact this
  rw [e2]; simp

end X211w2C

theorem OMA.solution : type_of% @OMA.S_mo_293603.main :=
  ⟨X211w2C.part1, X211w2C.part2.1, X211w2C.part2.2, X211w2C.part3, X211w2C.part4, X211w2C.part5⟩
