import OMAStatements.S_mo_113936
import Mathlib.Tactic

namespace W17P113936
open OMA.S_mo_113936

variable {R : Type}

lemma add_zero' (ring : RingData R) (a : R) : ring.add a ring.zero = a := by
  rw [ring.add_comm, ring.zero_add]

lemma neg_add' (ring : RingData R) (a : R) : ring.add (ring.neg a) a = ring.zero := by
  rw [ring.add_comm]; exact ring.add_neg a

lemma tele_key (ring : RingData R) (x y z : R) :
    ring.add (ring.add x (ring.neg y)) (ring.add y (ring.neg z)) = ring.add x (ring.neg z) := by
  rw [ring.add_assoc x (ring.neg y) (ring.add y (ring.neg z)),
    ← ring.add_assoc (ring.neg y) y (ring.neg z), neg_add' ring, ring.zero_add]

lemma eq_of_sub_zero (ring : RingData R) {x y : R}
    (h : ring.add x (ring.neg y) = ring.zero) : x = y := by
  calc x = ring.add x ring.zero := (add_zero' ring x).symm
    _ = ring.add x (ring.add (ring.neg y) y) := by rw [neg_add' ring]
    _ = ring.add (ring.add x (ring.neg y)) y := (ring.add_assoc _ _ _).symm
    _ = ring.add ring.zero y := by rw [h]
    _ = y := ring.zero_add y

lemma self_add_self (ring : RingData R) {x : R} (h : x = ring.add x x) : x = ring.zero := by
  have h2 : ring.add x (ring.neg x) = ring.add (ring.add x x) (ring.neg x) := by rw [← h]
  rw [ring.add_neg, ring.add_assoc, ring.add_neg, add_zero' ring] at h2
  exact h2.symm

lemma zero_mul' (ring : RingData R) (c : R) : ring.mul ring.zero c = ring.zero := by
  have h := ring.right_distrib ring.zero ring.zero c
  rw [ring.zero_add] at h
  exact self_add_self ring h

lemma tele (ring : RingData R) (F : IdealFiltration ring) (u : AdicTower ring F) :
    ∀ (a d : Nat), F.mem a (ring.add (u.seq (a + d)) (ring.neg (u.seq a))) := by
  intro a d
  induction d with
  | zero =>
    rw [Nat.add_zero, ring.add_neg]
    exact F.mem_zero a
  | succ d ih =>
    have hstep : F.mem a (ring.add (u.seq (a + d + 1)) (ring.neg (u.seq (a + d)))) :=
      F.antitone a (a + d) _ (Nat.le_add_right a d) (u.compat (a + d))
    have := F.mem_add a _ _ hstep ih
    rw [tele_key] at this
    rw [show a + (d + 1) = a + d + 1 from rfl]
    exact this

lemma tele' (ring : RingData R) (F : IdealFiltration ring) (u : AdicTower ring F)
    (a b : Nat) (hab : a ≤ b) : F.mem a (ring.add (u.seq b) (ring.neg (u.seq a))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact tele ring F u a d

end W17P113936

namespace W17P113936B
open OMA.S_mo_113936

variable {K : Type}

lemma fpsX_two (R : RingData K) (j : Nat) : fpsX R (j + 2) = R.zero := rfl

lemma sum_x (R : RingData K) (f : FPS K) (n : Nat) :
    ∀ j, 1 ≤ j → fpsSum R j (fun i => R.mul (fpsX R i) (f (n - i))) = f (n - 1) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      show R.add (fpsSum R 0 (fun i => R.mul (fpsX R i) (f (n - i))))
        (R.mul (fpsX R 1) (f (n - 1))) = f (n - 1)
      show R.add (R.mul (fpsX R 0) (f (n - 0))) (R.mul (fpsX R 1) (f (n - 1))) = f (n - 1)
      rw [show fpsX R 0 = R.zero from rfl, show fpsX R 1 = R.one from rfl,
        W17P113936.zero_mul' R, R.one_mul, R.zero_add]
    · have hjj : j = (j - 1) + 1 := by omega
      show R.add (fpsSum R j (fun i => R.mul (fpsX R i) (f (n - i))))
        (R.mul (fpsX R (j + 1)) (f (n - (j + 1)))) = f (n - 1)
      rw [ih hj1, show fpsX R (j + 1) = R.zero by rw [hjj]; exact fpsX_two R (j - 1),
        W17P113936.zero_mul' R, W17P113936.add_zero' R]

lemma mul_x_eq_shift (R : RingData K) (f : FPS K) : fpsMul R (fpsX R) f = fpsShift R f := by
  funext n
  cases n with
  | zero =>
    show fpsSum R 0 (fun i => R.mul (fpsX R i) (f (0 - i))) = R.zero
    show R.mul (fpsX R 0) (f (0 - 0)) = R.zero
    rw [show fpsX R 0 = R.zero from rfl, W17P113936.zero_mul' R]
  | succ n =>
    show fpsSum R (n + 1) (fun i => R.mul (fpsX R i) (f (n + 1 - i))) = f n
    rw [sum_x R f (n + 1) (n + 1) (by omega)]
    norm_num

end W17P113936B

namespace W17P113936C
open OMA.S_mo_113936

lemma mul_x (a : F2Dual) : f2DualMul f2DualX a = ⟨false, a.c0⟩ := by
  cases a with
  | mk c0 c1 => cases c0 <;> cases c1 <;> rfl

lemma exists_iff (a : F2Dual) : (∃ b : F2Dual, f2DualMul f2DualX b = a) ↔ a.c0 = false := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [mul_x]
  · intro h
    refine ⟨⟨a.c1, false⟩, ?_⟩
    rw [mul_x]
    cases a with
    | mk c0 c1 =>
      simp only at h
      subst h
      rfl

end W17P113936C

open W17P113936 W17P113936B W17P113936C OMA.S_mo_113936 in
theorem OMA.solution : type_of% @OMA.S_mo_113936.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro R ring F G N hN hFG hGF
    refine ⟨fun t => ⟨t.seq, fun n => hFG n _ (t.compat n)⟩,
      fun u => ⟨fun n => u.seq (N * n), fun n => hGF n _ ?_⟩, ?_, ?_⟩
    · exact tele' ring G u (N * n) (N * (n + 1)) (by nlinarith)
    · intro t n
      exact tele' ring F t n (N * n) (by nlinarith)
    · intro u n
      exact tele' ring G u n (N * n) (by nlinarith)
  · intro R ring t n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := t.compat n
      have h2 : t.seq (n + 1) = t.seq n := eq_of_sub_zero ring h
      rw [h2, ih]
  · intro K R
    refine ⟨fun f => mul_x_eq_shift R f, ?_, ?_, fun c => ⟨fun _ => c, rfl⟩⟩
    · intro f g h
      rw [mul_x_eq_shift, mul_x_eq_shift] at h
      funext n
      exact congrFun h (n + 1)
    · intro f
      constructor
      · intro h
        refine ⟨fun n => f (n + 1), ?_⟩
        refine (mul_x_eq_shift R (fun n => f (n + 1))).trans ?_
        funext n
        cases n with
        | zero => exact h.symm
        | succ n => rfl
      · rintro ⟨g, rfl⟩
        rw [mul_x_eq_shift]
        rfl
  · refine ⟨rfl, ?_, fun a => (exists_iff a).symm, fun c => ⟨⟨c, false⟩, rfl⟩,
      fun a => by rw [mul_x]; rfl, ?_⟩
    · intro a
      rw [mul_x, exists_iff a]
      constructor
      · intro h
        exact congrArg F2Dual.c1 h
      · intro h
        rw [h]
        rfl
    · intro m s r hs hr hcon
      have hs0 : ∀ i, s false i = f2DualZero := by
        intro i
        have h := hs f2DualZero false i
        rw [show (f2DualEps f2DualZero && false) = false from rfl] at h
        rw [← h]
        cases hsv : s false i with
        | mk c0 c1 => cases c0 <;> cases c1 <;> rfl
      have h1 : ∀ i, (s true i).c0 = false := by
        intro i
        have h := hs f2DualX true i
        rw [show (f2DualEps f2DualX && true) = false from rfl, hs0 i, mul_x] at h
        exact congrArg F2Dual.c1 h
      have hv : (fun i => f2DualMul f2DualX (⟨(s true i).c1, false⟩ : F2Dual)) = s true := by
        funext i
        rw [mul_x]
        have hb := h1 i
        cases hsv : s true i with
        | mk c0 c1 =>
          rw [hsv] at hb
          simp only at hb
          subst hb
          rfl
      have h2 := hr f2DualX (fun i => (⟨(s true i).c1, false⟩ : F2Dual))
      rw [hv, show f2DualEps f2DualX = false from rfl] at h2
      rw [h2] at hcon
      exact absurd hcon (by simp)
