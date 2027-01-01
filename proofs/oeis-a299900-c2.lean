import OMAStatements.S_oeis_a299900_c2

open OMA.S_oeis_a299900_c2

private theorem multJump (f : Seq) (d : Nat) (w : Int) (h : ∀ n ≥ 5, jump d f n = w)
    (n : Nat) (hn : 5 ≤ n) (k : Nat) : f (n+d*k) = f n + k*w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := h (n+d*k) (by omega)
    unfold jump at e
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    omega

private theorem commute (f : Seq) (d e n : Nat) :
    jump d (jump e f) n = jump e (jump d f) n := by
  unfold jump
  rw [Nat.add_right_comm n d e]
  omega

private theorem distribute (f : Seq) (d n : Nat) :
    jump d (oct f) n = oct (jump d f) n := by
  simp only [jump, oct, Nat.add_assoc, Nat.add_comm d 2, Nat.add_comm d 4,
    Nat.add_comm d 6, Nat.add_comm d 8, Nat.add_comm d 10, Nat.add_comm d 12, Nat.add_comm d 14]
  omega

private theorem triple (f : Seq) (h : ∀ n ≥ 5, tri (jump 21 f) n = 19008) :
    ∀ n ≥ 5, jump 63 f n = 19008 := by
  let r := jump 21 f
  have period (n : Nat) (hn : 5 ≤ n) : jump 9 r n = 0 := by
    have a : tri r n = 19008 := h n hn
    have b : tri r (n+3) = 19008 := h _ (by omega)
    norm_num [jump, tri, Nat.add_assoc] at a b ⊢
    omega
  intro n hn
  have a : r (n+21) = r (n+3) := by
    simpa only [Nat.add_assoc, mul_zero, add_zero] using
      multJump r 9 0 period (n+3) (by omega) 2
  have b : r (n+42) = r (n+6) := by
    simpa only [Nat.add_assoc, mul_zero, add_zero] using
      multJump r 9 0 period (n+6) (by omega) 4
  have e : r n + r (n+3) + r (n+6) = 19008 := h n hn
  rw [← a, ← b] at e
  norm_num [r, jump, Nat.add_assoc] at e ⊢
  omega

private theorem scale (f : Seq) (h : ∀ n ≥ 5, jump 63 (oct f) n = 19008) :
    ∀ n ≥ 5, jump 1008 f n = 38016 := by
  let s := jump 63 f
  let g := jump 1008 f
  have base (n) (hn : 5 ≤ n) : oct s n = 19008 := (distribute f 63 n).symm.trans (h n hn)
  have p16 (n) (hn : 5 ≤ n) : jump 16 s n = 0 := by
    have a := base n hn
    have b := base (n+2) (by omega)
    norm_num [oct, jump, Nat.add_assoc] at a b ⊢
    omega
  have p63 (n) (hn : 5 ≤ n) : jump 63 (jump 16 f) n = 0 :=
    (commute f 63 16 n).trans (p16 n hn)
  have g63 (n) (hn : 5 ≤ n) : jump 63 g n = 0 := by
    rw [show g = jump 1008 f from rfl, commute]
    have e : s (n+1008) = s n := by
      simpa only [mul_zero, add_zero] using multJump s 16 0 p16 n hn 63
    exact sub_eq_zero.mpr e
  have g16 (n) (hn : 5 ≤ n) : jump 16 g n = 0 := by
    rw [show g = jump 1008 f from rfl, commute]
    apply sub_eq_zero.mpr
    simpa only [mul_zero, add_zero] using multJump (jump 16 f) 63 0 p63 n hn 16
  have g1 (n) (hn : 5 ≤ n) : jump 1 g n = 0 := by
    have a := g63 (n+1) (by omega)
    have b : g (n+64) = g n := by
      simpa only [mul_zero, add_zero] using multJump g 16 0 g16 n hn 4
    norm_num [jump,Nat.add_assoc] at a ⊢
    omega
  intro n hn
  have total : oct g n = 16 * 19008 := by
    rw [show g = jump 1008 f from rfl, ← distribute]
    have e := multJump (oct f) 63 19008 h n hn 16
    change oct f (n+1008) = oct f n + 16 * 19008 at e
    unfold jump
    omega
  have same (k : Nat) : g (n+k) = g n := by
    simpa using multJump g 1 0 g1 n hn k
  unfold oct at total
  rw [same 2, same 4, same 6, same 8, same 10, same 12, same 14] at total
  change g n = _
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a299900_c2.main := by
  intro a init recA
  have const (n : Nat) (hn : 5 ≤ n) : block a n = 19008 := by
    induction hn with
    | refl => exact init
    | step hm ih => exact (recA _ hm).trans ih
  have eq := scale (jump 12 a) (triple _ const)
  let b : Seq := fun n => jump 1008 a n - 3168*n - 1584*1008
  let c : Seq := fun n => 1008*a n - 1584*(n:Int)^2 - b n * n
  have per (n) (hn : 5 ≤ n) : jump 12 b n = 0 := by
    have e := (commute a 12 1008 n).trans (eq n hn)
    simp only [b,jump,Nat.cast_add,Nat.cast_ofNat] at e ⊢
    omega
  refine ⟨b,c,?_⟩
  intro n hn
  refine ⟨sub_eq_zero.mp (per n hn), ?_, ?_⟩
  · have bn : b (n+1008) = b n := by
      simpa only [add_zero, mul_zero] using multJump b 12 0 per n hn 84
    unfold c
    rw [bn]
    simp only [b, jump, Nat.cast_add, Nat.cast_ofNat]
    ring
  · unfold c
    ring
