import OMAStatements.S_mo_160810_c2
import Mathlib

/-! `C (n+1)` is `q^n` modulo `H_n T_n H_n`, the full twist is central, and `H_(n+1) = H_n + H_n T_n H_n`. -/

namespace P160810
open OMA.S_mo_160810_c2

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {q : K} {T : ℕ → A} {τ : A →ₗ[K] K}

lemma T_mem {i n : ℕ} (h : i < n) : T i ∈ H K T n := Algebra.subset_adjoin ⟨i, h, rfl⟩

lemma H_mono {m n : ℕ} (h : m ≤ n) : H K T m ≤ H K T n :=
  Algebra.adjoin_mono fun _ ⟨i, hi, e⟩ => ⟨i, by omega, e⟩

lemma C_mem (n : ℕ) : C T n ∈ H K T n := by
  induction n with
  | zero => exact one_mem _
  | succ n ih =>
    exact mul_mem (mul_mem (T_mem (Nat.lt_succ_self n)) (H_mono (Nat.le_succ n) ih)) (T_mem (Nat.lt_succ_self n))

lemma FT_mem (n : ℕ) : FT T n ∈ H K T n := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem (H_mono (Nat.le_succ n) ih) (C_mem _)

/-- `T j` commutes with `H n` for `n < j` -/
lemma comm_far (hT : IsHecke q T) {n j : ℕ} (h : n < j) {x : A} (hx : x ∈ H K T n) : x * T j = T j * x := by
  have : H K T n ≤ Subalgebra.centralizer K {T j} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact (hT.2.2 i j (by omega)).symm
  have := (Subalgebra.mem_centralizer_iff K).1 (this hx) (T j) rfl
  exact this.symm

/-- `C n` commutes with `T i` for `i + 1 < n` -/
lemma C_comm (hT : IsHecke q T) (n : ℕ) : ∀ i, i + 1 < n → C T n * T i = T i * C T n := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i hi
    change T n * C T n * T n * T i = T i * (T n * C T n * T n)
    by_cases h : i + 1 < n
    · have e := hT.2.2 i n (by omega)
      calc T n * C T n * T n * T i = T n * C T n * (T i * T n) := by rw [e]; noncomm_ring
        _ = T n * (C T n * T i) * T n := by noncomm_ring
        _ = (T n * T i) * C T n * T n := by rw [ih i h]; noncomm_ring
        _ = _ := by rw [← e]; noncomm_ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : i = m := by omega
      subst this
      have b := hT.2.1 i
      have c : C T i * T (i + 1) = T (i + 1) * C T i := comm_far (K := K) hT (Nat.lt_succ_self i) (C_mem i)
      change T (i + 1) * (T i * C T i * T i) * T (i + 1) * T i = T i * (T (i + 1) * (T i * C T i * T i) * T (i + 1))
      calc T (i + 1) * (T i * C T i * T i) * T (i + 1) * T i
          = T (i + 1) * T i * C T i * (T i * T (i + 1) * T i) := by noncomm_ring
        _ = T (i + 1) * T i * (C T i * T (i + 1)) * T i * T (i + 1) := by rw [b]; noncomm_ring
        _ = (T (i + 1) * T i * T (i + 1)) * C T i * T i * T (i + 1) := by rw [c]; noncomm_ring
        _ = _ := by rw [← b]; noncomm_ring

lemma C_comm_H (hT : IsHecke q T) (n : ℕ) {x : A} (hx : x ∈ H K T n) : C T (n + 1) * x = x * C T (n + 1) := by
  have : H K T n ≤ Subalgebra.centralizer K {C T (n + 1)} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact C_comm hT (n + 1) i (by omega)
  exact (Subalgebra.mem_centralizer_iff K).1 (this hx) _ rfl

/-- the full twist is central -/
lemma FT_comm (hT : IsHecke q T) (n : ℕ) : ∀ i < n, FT T n * T i = T i * FT T n := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i hi
    change FT T n * C T (n + 1) * T i = T i * (FT T n * C T (n + 1))
    by_cases h : i < n
    · rw [mul_assoc, C_comm hT (n + 1) i (by omega), ← mul_assoc, ih i h, mul_assoc]
    · have hin : i = n := by omega
      subst hin
      cases i with
      | zero => simp [FT, C, mul_assoc]
      | succ m =>
        have c : FT T m * T (m + 1) = T (m + 1) * FT T m := comm_far (K := K) hT (Nat.lt_succ_self m) (FT_mem m)
        have d : C T (m + 1 + 1) * C T (m + 1) = C T (m + 1) * C T (m + 1 + 1) := C_comm_H (K := K) hT _ (C_mem _)
        have e : C T (m + 1 + 1) = T (m + 1) * C T (m + 1) * T (m + 1) := rfl
        change FT T m * C T (m + 1) * C T (m + 1 + 1) * T (m + 1) = T (m + 1) * (FT T m * C T (m + 1) * C T (m + 1 + 1))
        calc _ = FT T m * (C T (m + 1) * C T (m + 1 + 1)) * T (m + 1) := by noncomm_ring
          _ = FT T m * (T (m + 1) * C T (m + 1) * T (m + 1) * C T (m + 1)) * T (m + 1) := by rw [← d, e]
          _ = (FT T m * T (m + 1)) * C T (m + 1) * (T (m + 1) * C T (m + 1) * T (m + 1)) := by noncomm_ring
          _ = _ := by rw [c, ← e]; noncomm_ring

lemma FT_comm_H (hT : IsHecke q T) (n : ℕ) {x : A} (hx : x ∈ H K T n) : FT T n * x = x * FT T n := by
  have : H K T n ≤ Subalgebra.centralizer K {FT T n} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact FT_comm hT n i hi
  exact (Subalgebra.mem_centralizer_iff K).1 (this hx) _ rfl

/-- the span of `H_n T_n H_n` -/
def N (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] (T : ℕ → A) (n : ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ a ∈ H K T n, ∃ b ∈ H K T n, x = a * T n * b}

lemma N_mul {n : ℕ} {a b x : A} (ha : a ∈ H K T n) (hb : b ∈ H K T n) (hx : x ∈ N K T n) : a * x * b ∈ N K T n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, d, hd, rfl⟩ := hx
    exact Submodule.subset_span ⟨a * c, mul_mem ha hc, d * b, mul_mem hd hb, by noncomm_ring⟩
  | zero => simp
  | add x y _ _ h1 h2 => rw [mul_add, add_mul]; exact add_mem h1 h2
  | smul c x _ h => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ h

lemma N_mul_left {n : ℕ} {a x : A} (ha : a ∈ H K T n) (hx : x ∈ N K T n) : a * x ∈ N K T n := by
  simpa using N_mul ha (one_mem _) hx

lemma tau_N (hτ : IsCoeffId T τ) {n : ℕ} {x : A} (hx : x ∈ N K T n) : τ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, d, hd, rfl⟩ := hx
    rw [hτ.2.1, ← mul_assoc]; exact hτ.2.2 n _ (mul_mem hd hc)
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul c x _ h => rw [map_smul, h, smul_zero]

lemma T_mem_N (n : ℕ) : T n ∈ N K T n := Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by simp⟩

/-- `T n N_(n-1) T n ⊂ N_n` -/
lemma TNT (hT : IsHecke q T) {n : ℕ} {x : A} (hx : x ∈ N K T n) : T (n + 1) * x * T (n + 1) ∈ N K T (n + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, d, hd, rfl⟩ := hx
    have e1 := comm_far hT (Nat.lt_succ_self n) hc
    have e2 := comm_far hT (Nat.lt_succ_self n) hd
    have b := hT.2.1 n
    have hn : T n ∈ H K T (n + 1) := T_mem (Nat.lt_succ_self n)
    refine Submodule.subset_span ⟨c * T n, mul_mem (H_mono (Nat.le_succ n) hc) hn, T n * d,
      mul_mem hn (H_mono (Nat.le_succ n) hd), ?_⟩
    calc T (n + 1) * (c * T n * d) * T (n + 1) = (T (n + 1) * c) * T n * (d * T (n + 1)) := by noncomm_ring
      _ = c * (T (n + 1) * T n * T (n + 1)) * d := by rw [← e1, e2]; noncomm_ring
      _ = _ := by rw [← b]; noncomm_ring
  | zero => simp
  | add x y _ _ h1 h2 => rw [mul_add, add_mul]; exact add_mem h1 h2
  | smul c x _ h => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ h

lemma C_mod (hT : IsHecke q T) (n : ℕ) : C T (n + 1) - (q ^ (n + 1)) • (1 : A) ∈ N K T n := by
  induction n with
  | zero =>
    have : C T (0 + 1) - (q ^ (0 + 1)) • (1 : A) = (q - 1) • T 0 := by
      simp only [C, mul_one, hT.1 0, zero_add, pow_one]; abel
    rw [this]; exact Submodule.smul_mem _ _ (T_mem_N 0)
  | succ n ih =>
    have h := TNT hT ih
    have e : C T (n + 1 + 1) - (q ^ (n + 1 + 1)) • (1 : A)
        = T (n + 1) * (C T (n + 1) - (q ^ (n + 1)) • (1 : A)) * T (n + 1) + (q ^ (n + 1) * (q - 1)) • T (n + 1) := by
      change T (n + 1) * C T (n + 1) * T (n + 1) - _ = _
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hT.1, smul_add, smul_smul, smul_smul, pow_succ q (n + 1)]
      abel
    rw [e]; exact add_mem h (Submodule.smul_mem _ _ (T_mem_N _))

/-- `τ (x C_(n+1)) = q^(n+1) τ x` for `x ∈ H_n` -/
lemma tau_C (hT : IsHecke q T) (hτ : IsCoeffId T τ) {n : ℕ} {x : A} (hx : x ∈ H K T n) :
    τ (x * C T (n + 1)) = q ^ (n + 1) * τ x := by
  have := tau_N hτ (N_mul_left hx (C_mod hT n))
  rw [mul_sub, map_sub, mul_smul_comm, mul_one, map_smul, smul_eq_mul, sub_eq_zero] at this
  exact this

/-- the second Markov rule before normalising -/
lemma tau_T (hT : IsHecke q T) (hτ : IsCoeffId T τ) {n : ℕ} {h : A} (hh : h ∈ H K T n) :
    τ (T n * h * FT T (n + 1)) = (q - 1) * q ^ (n + 1) * τ (h * FT T n) := by
  have e : τ (T n * h * FT T (n + 1)) = τ ((h * FT T n * (T n * C T n)) * (T n * T n)) := by
    rw [mul_assoc, hτ.2.1]
    change τ (h * (FT T n * (T n * C T n * T n)) * T n) = _
    congr 1; noncomm_ring
  have hm : C T n * (h * FT T n) ∈ H K T n := mul_mem (C_mem n) (mul_mem hh (FT_mem n))
  have z : τ (h * FT T n * (T n * C T n)) = 0 := by
    rw [← mul_assoc, hτ.2.1, ← mul_assoc]; exact hτ.2.2 n _ hm
  rw [e, hT.1, mul_add, map_add, mul_smul_comm, mul_smul_comm, mul_one, map_smul, map_smul, z, smul_zero, add_zero]
  have : h * FT T n * (T n * C T n) * T n = h * FT T n * C T (n + 1) := by
    change _ = h * FT T n * (T n * C T n * T n); noncomm_ring
  rw [this, tau_C hT hτ (mul_mem hh (FT_mem n)), smul_eq_mul]; ring

lemma choose_succ (n : ℕ) : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
  rw [Nat.choose_succ_succ' (n + 1) 1]; simp [add_comm]

def G (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] (T : ℕ → A) (n : ℕ) : Submodule K A :=
  Subalgebra.toSubmodule (H K T n) ⊔ N K T n

lemma H_le_G {n : ℕ} {x : A} (hx : x ∈ H K T n) : x ∈ G K T n := Submodule.mem_sup_left hx
lemma N_le_G {n : ℕ} {x : A} (hx : x ∈ N K T n) : x ∈ G K T n := Submodule.mem_sup_right hx

lemma G_mul {n : ℕ} {a b x : A} (ha : a ∈ H K T n) (hb : b ∈ H K T n) (hx : x ∈ G K T n) : a * x * b ∈ G K T n := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [mul_add, add_mul]
  exact add_mem (H_le_G (mul_mem (mul_mem ha hy) hb)) (N_le_G (N_mul ha hb hz))

lemma TT_mem (hT : IsHecke q T) {n : ℕ} {a : A} (ha : a ∈ H K T n) (e : a * T n = T n * a) :
    T n * a * T n ∈ G K T n := by
  have : T n * a * T n = (q - 1) • (1 * T n * a) + q • a := by
    rw [mul_assoc, e, ← mul_assoc, hT.1, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul]
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ (N_le_G (Submodule.subset_span ⟨1, one_mem _, a, ha, rfl⟩)))
    (Submodule.smul_mem _ _ (H_le_G ha))

lemma H_succ_of (n : ℕ) (P : ∀ x ∈ H K T n, T n * x * T n ∈ G K T n) :
    ∀ x ∈ H K T (n + 1), x ∈ G K T n := by
  let S : Subalgebra K A :=
    { carrier := {x | ∀ y ∈ G K T n, x * y ∈ G K T n}
      mul_mem' := fun {a b} ha hb y hy => by rw [mul_assoc]; exact ha _ (hb _ hy)
      add_mem' := fun {a b} ha hb y hy => by rw [add_mul]; exact add_mem (ha _ hy) (hb _ hy)
      algebraMap_mem' := fun c y hy => by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hy }
  have hS : H K T (n + 1) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, hi, rfl⟩ y hy
    by_cases h : i < n
    · simpa using G_mul (T_mem h) (one_mem _) hy
    · have : i = n := by omega
      subst this
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      rw [mul_add]
      refine add_mem (N_le_G (Submodule.subset_span ⟨1, one_mem _, a, ha, by rw [one_mul]⟩)) ?_
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, d, hd, rfl⟩ := hx
        have := G_mul (one_mem _) hd (P c hc)
        rw [one_mul] at this
        convert this using 1; noncomm_ring
      | zero => simp
      | add x y _ _ h1 h2 =>
        rw [mul_add]
        exact add_mem (h1 (add_mem (H_le_G ha) (N_le_G ‹_›))) (h2 (add_mem (H_le_G ha) (N_le_G ‹_›)))
      | smul c x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ (h (add_mem (H_le_G ha) (N_le_G ‹_›)))
  intro x hx
  simpa using hS hx 1 (H_le_G (one_mem _))

lemma H_zero {x : A} (hx : x ∈ H K T 0) : ∃ c : K, x = c • (1 : A) := by
  have : H K T 0 = ⊥ := by
    rw [H, show {x | ∃ i < 0, x = T i} = (∅ : Set A) by ext; simp, Algebra.adjoin_empty]
  rw [this] at hx
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hx
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩

/-- `H_(n+1) = H_n + H_n T_n H_n` -/
lemma H_succ (hT : IsHecke q T) (n : ℕ) : ∀ x ∈ H K T (n + 1), x ∈ G K T n := by
  induction n with
  | zero =>
    refine H_succ_of 0 fun x hx => ?_
    obtain ⟨c, rfl⟩ := H_zero hx
    exact TT_mem hT hx (by simp)
  | succ n ih =>
    refine H_succ_of (n + 1) fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ih x hx)
    rw [mul_add, add_mul]
    exact add_mem (TT_mem hT (H_mono (Nat.le_succ n) ha) (comm_far hT (Nat.lt_succ_self n) ha)) (N_le_G (TNT hT hb))

lemma markov_zero {z : K} {M : ℕ → A → K} (hM : IsMarkov z T M) (n : ℕ) : M n 0 = 0 := by
  have := hM.1 n 0 (zero_mem _) 0 (zero_mem _) 1
  simp only [smul_zero, add_zero, one_mul] at this
  simpa using this

/-- two Markov families with the same parameter agree -/
lemma markov_unique (hT : IsHecke q T) {z : K} {M M' : ℕ → A → K} (hM : IsMarkov z T M) (hM' : IsMarkov z T M')
    (n : ℕ) : ∀ h ∈ H K T n, M n h = M' n h := by
  induction n with
  | zero =>
    intro h hh
    obtain ⟨c, rfl⟩ := H_zero hh
    have a := hM.1 0 1 (one_mem _) 0 (zero_mem _) c
    have b := hM'.1 0 1 (one_mem _) 0 (zero_mem _) c
    rw [add_zero, markov_zero hM, hM.2.2.1] at a
    rw [add_zero, markov_zero hM', hM'.2.2.1] at b
    rw [a, b]
  | succ n ih =>
    intro h hh
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (H_succ hT n h hh)
    have hTn : T n ∈ H K T (n + 1) := T_mem (Nat.lt_succ_self n)
    have key : b ∈ H K T (n + 1) ∧ M (n + 1) b = M' (n + 1) b := by
      clear hh
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, d, hd, rfl⟩ := hx
        have hc' := H_mono (Nat.le_succ n) hc
        have hd' := H_mono (Nat.le_succ n) hd
        have hdc := mul_mem hd hc
        refine ⟨mul_mem (mul_mem hc' hTn) hd', ?_⟩
        rw [mul_assoc, hM.2.1 _ _ hc' _ (mul_mem hTn hd'), hM'.2.1 _ _ hc' _ (mul_mem hTn hd'), mul_assoc,
          hM.2.2.2.2 n _ hdc, hM'.2.2.2.2 n _ hdc, ih _ hdc]
      | zero => exact ⟨zero_mem _, by rw [markov_zero hM, markov_zero hM']⟩
      | add x y _ _ h1 h2 =>
        refine ⟨add_mem h1.1 h2.1, ?_⟩
        have e1 := hM.1 _ x h1.1 y h2.1 1
        have e2 := hM'.1 _ x h1.1 y h2.1 1
        rw [one_smul, one_mul] at e1 e2
        rw [e1, e2, h1.2, h2.2]
      | smul c x _ h =>
        refine ⟨Subalgebra.smul_mem _ h.1 c, ?_⟩
        have e1 := hM.1 _ x h.1 0 (zero_mem _) c
        have e2 := hM'.1 _ x h.1 0 (zero_mem _) c
        rw [add_zero, markov_zero hM] at e1
        rw [add_zero, markov_zero hM'] at e2
        rw [e1, e2, h.2]
    have ha' := H_mono (Nat.le_succ n) ha
    have e1 := hM.1 _ a ha' b key.1 1
    have e2 := hM'.1 _ a ha' b key.1 1
    rw [one_smul, one_mul] at e1 e2
    rw [e1, e2, key.2, hM.2.2.2.1 n a ha, hM'.2.2.2.1 n a ha, ih a ha]

lemma rhs_markov (h0 : q ≠ 0) (h1 : q ≠ 1) (hT : IsHecke q T) (hτ : IsCoeffId T τ) :
    IsMarkov (1 / (q - 1)) T (rhs q T τ) := by
  have hq : q - 1 ≠ 0 := sub_ne_zero.2 h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n x _ y _ c
    simp only [rhs, add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]; ring
  · intro n x hx y _
    simp only [rhs]
    congr 1
    rw [mul_assoc, hτ.2.1, mul_assoc, FT_comm_H hT n hx, ← mul_assoc]
  · simp [rhs, FT, hτ.1]
  · intro n h hh
    simp only [rhs, FT]
    rw [← mul_assoc, tau_C hT hτ (mul_mem hh (FT_mem n)), choose_succ, pow_add]
    field_simp
    ring
  · intro n h hh
    simp only [rhs]
    rw [tau_T hT hτ hh, choose_succ, pow_add]
    field_simp
    ring

end P160810

open P160810 OMA.S_mo_160810_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_160810_c2.main := by
  intro K A _ _ _ q T τ h0 h1 hT hτ
  have R := rhs_markov h0 h1 hT hτ
  refine ⟨R, fun M hM n h hh => markov_unique hT hM R n h hh, fun h2 M hM e => ?_⟩
  have hq : q - 1 ≠ 0 := sub_ne_zero.2 h1
  have hq' : 1 - q ≠ 0 := sub_ne_zero.2 h1.symm
  have a := hM.2.2.2.2 0 1 (one_mem _)
  have b := R.2.2.2.2 0 1 (one_mem _)
  rw [mul_one] at a b
  rw [a, b, hM.2.2.1, R.2.2.1, div_eq_div_iff hq' hq] at e
  have : (2 : K) * (q - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · exact h2 h
  · exact hq h
