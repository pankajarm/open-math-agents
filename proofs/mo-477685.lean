import OMAStatements.S_mo_477685
import Mathlib

-- Credit: @pankajarm

namespace OMA.X98w4P477685

open OMA.S_mo_477685

abbrev UU (p : ℕ) [Fact p.Prime] := (AlgebraicClosure (ZMod p))ˣ

abbrev Idx (p : ℕ) := {d : ℕ // 0 < d ∧ Nat.Coprime d p}

theorem pdvd (p m n : ℕ) (h : m ∣ n) : p ^ m - 1 ∣ p ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  have := Nat.sub_dvd_pow_sub_pow (p ^ m) 1 k
  simpa [← pow_mul] using this

theorem ppos (p n : ℕ) [hp : Fact p.Prime] (hn : 0 < n) : 0 < p ^ n - 1 := by
  have : 2 ≤ p := hp.out.two_le
  have : p ≤ p ^ n := Nat.le_self_pow (by omega) p
  omega

theorem pcop (p n : ℕ) [hp : Fact p.Prime] (hn : 0 < n) : Nat.Coprime (p ^ n - 1) p := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
  intro h
  have h2 : p ∣ p ^ n := dvd_pow_self p (by omega)
  have h3 := Nat.dvd_sub h2 h
  have h4 : p ^ n - (p ^ n - 1) = 1 := by
    have := ppos p n hn
    omega
  rw [h4] at h3
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp h3)

theorem pow_fq {p : ℕ} [Fact p.Prime] {n : ℕ} {x : UU p} (hx : x ^ (p ^ n) = x) :
    x ^ (p ^ n - 1) = 1 := by
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have : x ^ (p ^ n - 1) * x = 1 * x := by
    rw [← pow_succ, Nat.sub_add_cancel h1, hx, one_mul]
  exact mul_right_cancel this

def idxOf (p : ℕ) [Fact p.Prime] (n : ℕ+) : Idx p :=
  ⟨p ^ (n : ℕ) - 1, ppos p n n.pos, pcop p n n.pos⟩

def nOf (p : ℕ) (d : Idx p) : ℕ+ := ⟨Nat.totient d.1, Nat.totient_pos.mpr d.2.1⟩

theorem dvd_nOf (p : ℕ) [hp : Fact p.Prime] (d : Idx p) : d.1 ∣ p ^ (nOf p d : ℕ) - 1 := by
  have h := Nat.ModEq.pow_totient (Nat.Coprime.symm d.2.2)
  have h1 : 1 ≤ p ^ Nat.totient d.1 := Nat.one_le_pow _ _ hp.out.pos
  exact (Nat.modEq_iff_dvd' h1).mp h.symm

theorem famL {p : ℕ} [Fact p.Prime] {x : ∀ _ : ℕ+, UU p} (hx : x ∈ normLimit p)
    (a b : ℕ+) (hab : (a : ℕ) ∣ b) (d : ℕ) (hd : d ∣ p ^ (a : ℕ) - 1) :
    x b ^ ((p ^ (b : ℕ) - 1) / d) = x a ^ ((p ^ (a : ℕ) - 1) / d) := by
  rw [← hx.2 a b hab, normMap, ← pow_mul, Nat.div_mul_div (pdvd p a b hab) hd]

theorem famL2 {p : ℕ} [Fact p.Prime] {x : ∀ _ : ℕ+, UU p} (hx : x ∈ normLimit p)
    (a a' : ℕ+) (d : ℕ) (hd : d ∣ p ^ (a : ℕ) - 1) (hd' : d ∣ p ^ (a' : ℕ) - 1) :
    x a ^ ((p ^ (a : ℕ) - 1) / d) = x a' ^ ((p ^ (a' : ℕ) - 1) / d) := by
  rw [← famL hx a (a * a') (by simp) d hd, ← famL hx a' (a * a') (by simp) d hd']

noncomputable def fwdF (p : ℕ) [Fact p.Prime] (x : ∀ _ : ℕ+, UU p) : ∀ _ : Idx p, UU p :=
  fun d => x (nOf p d) ^ ((p ^ (nOf p d : ℕ) - 1) / d.1)

def bwdF (p : ℕ) [Fact p.Prime] (y : ∀ _ : Idx p, UU p) : ∀ _ : ℕ+, UU p :=
  fun n => y (idxOf p n)

theorem fwd_mem {p : ℕ} [Fact p.Prime] {x : ∀ _ : ℕ+, UU p} (hx : x ∈ normLimit p) :
    fwdF p x ∈ rootLimit p := by
  refine ⟨fun d => ?_, fun d d' h => ?_⟩
  · simp only [fwdF]
    rw [← pow_mul, Nat.div_mul_cancel (dvd_nOf p d)]
    exact pow_fq (hx.1 _)
  · simp only [fwdF]
    rw [← pow_mul, Nat.div_mul_div (dvd_nOf p d') h]
    exact famL2 hx _ _ _ (dvd_trans h (dvd_nOf p d')) (dvd_nOf p d)

theorem bwd_mem {p : ℕ} [Fact p.Prime] {y : ∀ _ : Idx p, UU p} (hy : y ∈ rootLimit p) :
    bwdF p y ∈ normLimit p := by
  refine ⟨fun n => ?_, fun m n h => ?_⟩
  · change y (idxOf p n) ^ (p ^ (n : ℕ)) = y (idxOf p n)
    have h1 := hy.1 (idxOf p n)
    have h2 : p ^ (n : ℕ) = (p ^ (n : ℕ) - 1) + 1 := by
      have := ppos p n n.pos
      omega
    rw [h2, pow_succ]
    change y (idxOf p n) ^ (p ^ (n : ℕ) - 1) = 1 at h1
    rw [h1, one_mul]
  · simp only [bwdF, normMap]
    exact hy.2 (idxOf p m) (idxOf p n) (pdvd p m n h)

end OMA.X98w4P477685

open OMA.S_mo_477685 OMA.X98w4P477685 in
theorem OMA.solution : type_of% @OMA.S_mo_477685.main := by
  intro p _
  refine ⟨fun l m n hlm hmn x _ => ?_, ⟨?_⟩⟩
  · simp only [normMap]
    rw [← pow_mul, Nat.div_mul_div (pdvd p m n hmn) (pdvd p l m hlm)]
  · exact {
      toFun := fun x => ⟨fwdF p x.1, fwd_mem x.2⟩
      invFun := fun y => ⟨bwdF p y.1, bwd_mem y.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext n
        change x.1 (nOf p (idxOf p n)) ^ ((p ^ (nOf p (idxOf p n) : ℕ) - 1) / (p ^ (n : ℕ) - 1))
          = x.1 n
        rw [famL2 x.2 _ n (p ^ (n : ℕ) - 1) (dvd_nOf p (idxOf p n)) dvd_rfl,
          Nat.div_self (ppos p n n.pos), pow_one]
      right_inv := fun y => by
        apply Subtype.ext
        funext d
        change y.1 (idxOf p (nOf p d)) ^ ((p ^ (nOf p d : ℕ) - 1) / d.1) = y.1 d
        exact y.2.2 d (idxOf p (nOf p d)) (dvd_nOf p d)
      map_mul' := fun x y => by
        apply Subtype.ext
        funext d
        change (x.1 * y.1) (nOf p d) ^ _ = x.1 (nOf p d) ^ _ * y.1 (nOf p d) ^ _
        rw [Pi.mul_apply, mul_pow] }
