import OMAStatements.S_mo_334850_c2

/-
The lifting of the maximizing index follows the binary recursion in
De Angelis and Marcello, Wilf's Conjecture, Lemmas 15–16 and Theorem 2.
Here the shift estimate is obtained by working on integer sequences
instead of using their matrix congruences. The grade counts powers of
two in the iterated differences at distance two. T preserves grade,
T^3 - 1 raises it by one, and doubling the shift three times gives
the six-grade gain of T^24 - 1. The extra bit follows by controlling
the second differences separately at the first two scales.
-/

namespace OMA.P_mo_334850_c2

open OMA.S_mo_334850_c2

abbrev Seq := ℕ → ℤ

def T (f : Seq) (k : ℕ) : ℤ := k * f k - f (k+1)

def D (f : Seq) (k : ℕ) : ℤ := f (k+2) - f k

def S (f : Seq) (k : ℕ) : ℤ := f (k+2)

def R (f : Seq) : Seq := T (T (T f)) - f

def grade (l : ℕ) (f : Seq) : Prop :=
  ∀ j k : ℕ, (2:ℤ)^((l+j+1)/2) ∣ (D^[j] f) k

variable {l : ℕ} {f g : Seq}

theorem grade_val (h : grade l f) (k : ℕ) : (2:ℤ)^((l+1)/2) ∣ f k :=
  h 0 k

theorem grade_D (h : grade l f) : grade (l+1) (D f) := by
  intro j k
  rw [← Function.iterate_succ_apply, show l+1+j+1 = l+(j+1)+1 by omega]
  exact h (j+1) k

theorem iterD_add (j : ℕ) (f g : Seq) : D^[j] (f+g) = D^[j] f + D^[j] g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply',ih]
    funext n
    simp only [D, Pi.add_apply]
    ring

theorem iterD_scale (j : ℕ) (f : Seq) (c : ℤ) : D^[j] (c • f) = c • D^[j] f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply',ih]
    funext n
    simp only [D, Pi.smul_apply,smul_eq_mul]
    ring

theorem grade_add (hf : grade l f) (hg : grade l g) : grade l (f+g) := by
  intro j k
  rw [iterD_add,Pi.add_apply]
  exact dvd_add (hf j k) (hg j k)

theorem grade_scale (hf : grade l f) (c : ℤ) : grade l (c • f) := by
  intro j k
  rw [iterD_scale,Pi.smul_apply,smul_eq_mul]
  exact dvd_mul_of_dvd_right (hf j k) c

theorem grade_double (hf : grade l f) : grade (l+2) ((2:ℤ) • f) := by
  intro j k
  rw [iterD_scale,Pi.smul_apply,smul_eq_mul,show (l+2+j+1)/2 = (l+j+1)/2+1 by omega,pow_succ']
  exact mul_dvd_mul dvd_rfl (hf j k)

theorem grade_weaken {m : ℕ} (hf : grade l f) (h : m ≤ l) : grade m f :=
  fun j k => (pow_dvd_pow _ (by omega)).trans (hf j k)

theorem grade_shift (hf : grade l f) : grade l (S f) := by
  intro j k
  have h : D^[j] (S f) = S (D^[j] f) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply',ih]
      rfl
  rw [h]
  exact hf j (k+2)

-- A pointwise bound and a commutator bound suffice at all difference orders.
theorem grade_step {A : Seq → Seq} {q : ℕ} (h : ∀ l f, grade l f →
    (∀ k, (2:ℤ)^((l+q+1)/2) ∣ A f k) ∧
    ∃ g, grade (l+q+1) g ∧ D (A f) = A (D f) + g)
    (hf : grade l f) : grade (l+q) (A f) := by
  intro j
  induction j generalizing l f with
  | zero => exact (h l f hf).1
  | succ j ih =>
    obtain ⟨g,hg,he⟩ := (h l f hf).2
    intro k
    rw [Function.iterate_succ_apply,he,show l+q+(j+1)+1 = l+1+q+j+1 by omega]
    have h1 := ih (grade_D hf) k
    have h2 := hg j k
    rw [show l+q+1 = l+1+q by omega] at h2
    rw [iterD_add,Pi.add_apply]
    exact dvd_add h1 h2

theorem grade_T (hf : grade l f) : grade l (T f) := by
  apply grade_step (q := 0) _ hf
  intro m g hg
  constructor
  · intro k
    exact dvd_sub (dvd_mul_of_dvd_right (grade_val hg k) _) (grade_val hg (k+1))
  · refine ⟨(2:ℤ) • S g, grade_weaken (grade_double (grade_shift hg)) (by omega),?_⟩
    funext k
    simp only [T, D, S, Pi.add_apply, Pi.smul_apply, smul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    rw [show k+2+1 = k+1+2 by omega]
    ring

theorem R_formula (f : Seq) (k : ℕ) :
    R f k = ((k:ℤ)^3+3*k+2)*f k - (3*(k:ℤ)^2+3*k+2)*f (k+1) +
      (3*(k:ℤ)+3)*D f k - D f (k+1) := by
  simp only [R,T,D,Pi.sub_apply,Nat.cast_add,Nat.cast_one]
  rw [show k+1+1 = k+2 by omega,show k+2+1 = k+1+2 by omega]
  ring

theorem R_base (hf : grade l f) (k : ℕ) : (2:ℤ)^((l+2)/2) ∣ R f k := by
  have h1 : (2:ℤ) ∣ (k:ℤ)^3+3*k+2 := by
    rcases Int.even_or_odd (k:ℤ) with ⟨z,hz⟩|⟨z,hz⟩
    · refine ⟨4*z^3+3*z+1,?_⟩
      rw [hz]
      ring
    · refine ⟨4*z^3+6*z^2+6*z+3,?_⟩
      rw [hz]
      ring
  have h2 : (2:ℤ) ∣ 3*(k:ℤ)^2+3*k+2 := by
    rcases Int.even_or_odd (k:ℤ) with ⟨z,hz⟩|⟨z,hz⟩
    · refine ⟨6*z^2+3*z+1,?_⟩
      rw [hz]
      ring
    · refine ⟨6*z^2+9*z+4,?_⟩
      rw [hz]
      ring
  have h3 : (2:ℤ)^((l+2)/2) ∣ 2 * (2:ℤ)^((l+1)/2) := by
    rw [← pow_succ']
    exact pow_dvd_pow _ (by omega)
  rw [R_formula]
  exact dvd_sub (dvd_add (dvd_sub (h3.trans (mul_dvd_mul h1 (grade_val hf k)))
    (h3.trans (mul_dvd_mul h2 (grade_val hf (k+1)))))
    (dvd_mul_of_dvd_right (grade_val (grade_D hf) k) _)) (grade_val (grade_D hf) (k+1))

theorem grade_R (hf : grade l f) : grade (l+1) (R f) := by
  apply grade_step (q := 1) _ hf
  intro m g hg
  refine ⟨R_base hg, (2:ℤ) • ((3:ℤ) • T (T (S g)) + (6:ℤ) • T (S g) + (4:ℤ) • S g), ?_, ?_⟩
  · have hs := grade_shift hg
    exact grade_double (grade_add (grade_add (grade_scale (grade_T (grade_T hs)) 3)
      (grade_scale (grade_T hs) 6)) (grade_scale hs 4))
  · funext k
    simp only [R,T,S,D,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    simp only [show ∀ n : ℕ, n+2+1 = n+1+2 by intro n; omega]
    ring


def jump (n : ℕ) (f : Seq) : Seq := T^[n] f - f

theorem iter_add (n : ℕ) (f g : Seq) : T^[n] (f+g) = T^[n] f + T^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih]
    funext k
    simp only [T,Pi.add_apply]
    ring

theorem iter_sub (n : ℕ) (f g : Seq) : T^[n] (f-g) = T^[n] f - T^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih]
    funext k
    simp only [T,Pi.sub_apply]
    ring

theorem jump_double (n : ℕ) (f : Seq) :
    jump (n+n) f = (2:ℤ) • jump n f + jump n (jump n f) := by
  unfold jump
  rw [Function.iterate_add_apply,iter_sub]
  funext k
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem raise_double {n q d : ℕ} (h : ∀ l f, grade l f → grade (l+q) (jump n f))
    (h1 : d ≤ q+2) (h2 : d ≤ q+q) (hf : grade l f) : grade (l+d) (jump (n+n) f) := by
  rw [jump_double]
  have h3 := h l f hf
  exact grade_add (grade_weaken (grade_double h3) (by omega))
    (grade_weaken (h _ _ h3) (by omega))

theorem grade_24 (hf : grade l f) : grade (l+6) (jump 24 f) := by
  have h3 : ∀ l f, grade l f → grade (l+1) (jump 3 f) := fun _ _ h => grade_R h
  have h6 : ∀ l f, grade l f → grade (l+2) (jump 6 f) :=
    fun _ _ h => raise_double h3 (by decide) (by decide) h
  have h12 : ∀ l f, grade l f → grade (l+4) (jump 12 f) :=
    fun _ _ h => raise_double h6 (by decide) (by decide) h
  exact raise_double h12 (by decide) (by decide) hf

def stride (m : ℕ) := 24 * 2^m

theorem stride_succ (m : ℕ) : stride (m+1) = stride m + stride m := by
  unfold stride
  rw [pow_succ]
  ring

theorem grade_stride (m : ℕ) (hf : grade l f) : grade (l+(6+2*m)) (jump (stride m) f) := by
  induction m generalizing l f with
  | zero => exact grade_24 hf
  | succ m ih =>
    rw [stride_succ]
    exact raise_double (fun _ _ h => ih h) (by omega) (by omega) hf

theorem grade_one : grade 0 (fun _ => 1) := by
  intro j k
  cases j with
  | zero => norm_num
  | succ j =>
    have h : D (fun _ => 1) = (fun _ => 0) := by funext n; simp [D]
    rw [Function.iterate_succ_apply,h,Function.iterate_fixed (show D (fun _ => 0) = (fun _ => 0) by
      funext n; simp [D])]
    exact dvd_zero _

theorem grade_iter (n : ℕ) (hf : grade l f) : grade l (T^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact grade_T ih



-- Evaluation at zero extracts the alternating Stirling transform.
theorem moment (n : ℕ) (f : Seq) :
    T^[n] f 0 = ∑ k ∈ Finset.range (n+1), (-1:ℤ)^k * (Nat.stirlingSecond n k : ℤ) * f k := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,Finset.sum_range_succ' (n := n+1),Nat.stirlingSecond_succ_zero]
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero,Nat.stirlingSecond_succ_succ,
      Nat.cast_add,Nat.cast_mul,Nat.cast_succ,pow_succ]
    simp_rw [show ∀ k : ℕ, (-1:ℤ)^k * (Nat.stirlingSecond n k : ℤ) * T f k =
        (-1:ℤ)^k * (Nat.stirlingSecond n k : ℤ) * k * f k -
        (-1:ℤ)^k * (Nat.stirlingSecond n k : ℤ) * f (k+1) by intro k; unfold T; ring,
      Finset.sum_sub_distrib]
    simp_rw [show ∀ k : ℕ, (-1:ℤ)^k * -1 * (((k:ℤ)+1)*Nat.stirlingSecond n (k+1) +
        Nat.stirlingSecond n k) * f (k+1) =
        (-1:ℤ)^k * -1 * (Nat.stirlingSecond n (k+1) : ℤ) * (k+1) * f (k+1) -
        (-1:ℤ)^k * (Nat.stirlingSecond n k : ℤ) * f (k+1) by intro k; ring]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [pow_zero,Nat.cast_zero,mul_zero,zero_mul,add_zero,Nat.cast_succ,pow_succ]
    rw [Finset.sum_range_succ (n := n) (f := fun k => (-1:ℤ)^k * -1 *
      (Nat.stirlingSecond n (k+1) : ℤ) * (k+1) * f (k+1))]
    simp [Nat.stirlingSecond_eq_zero_of_lt (show n < n+1 by omega)]

theorem bell (n : ℕ) : T^[n] (fun _ => 1) 0 = Bpm n := by
  rw [moment]
  simp [Bpm]

def diff (m n : ℕ) : ℤ := Bpm (n + stride m) - Bpm n

def second (m n : ℕ) : ℤ := diff m (n+stride m) - diff m n

theorem diff_eq (m n : ℕ) :
    jump (stride m) (T^[n] (fun _ => 1)) 0 = diff m n := by
  rw [jump,Pi.sub_apply,← Function.iterate_add_apply,add_comm, bell,bell]
  rfl

theorem jump_iter (k n : ℕ) (f : Seq) : T^[n] (jump k f) = jump k (T^[n] f) := by
  rw [jump,iter_sub,← Function.iterate_add_apply,add_comm,Function.iterate_add_apply]
  rfl

theorem second_eq (m n : ℕ) :
    jump (stride m) (jump (stride m) (T^[n] (fun _ => 1))) 0 = second m n := by
  rw [jump,Pi.sub_apply,jump_iter,← Function.iterate_add_apply,add_comm,diff_eq,diff_eq]
  rfl

theorem second_dvd (m n : ℕ) : (2:ℤ)^(6+2*m) ∣ second m n := by
  rw [← second_eq]
  have h := grade_stride m (grade_stride m (grade_iter n grade_one))
  exact (pow_dvd_pow _ (by omega)).trans (grade_val h 0)

theorem third_dvd (n : ℕ) : (2:ℤ)^9 ∣ second 0 (n+stride 0) - second 0 n := by
  have h := grade_24 (grade_24 (grade_24 (grade_iter n grade_one)))
  have h1 := grade_val h 0
  change (2:ℤ)^9 ∣ jump (stride 0) (jump (stride 0) (jump (stride 0) (T^[n] (fun _ => 1)))) 0 at h1
  rw [jump,Pi.sub_apply,jump_iter,jump_iter,← Function.iterate_add_apply,add_comm,second_eq,second_eq] at h1
  exact h1

theorem diff_succ (m n : ℕ) : diff (m+1) n = 2 * diff m n + second m n := by
  unfold second diff
  rw [stride_succ, ← add_assoc]
  ring


theorem base14 : Bpm 14 % 256 = 96 := by decide +kernel

theorem base38 : Bpm 38 % 256 = 128 := by decide +kernel

theorem base62 : Bpm 62 % 256 = 32 := by decide +kernel


def idx (i : ℕ) := 24*i+14

theorem idx_succ (i : ℕ) : idx (i+1) = idx i + stride 0 := by
  unfold idx stride
  ring

theorem second_zero (i : ℕ) : second 0 (idx i) ≡ 128 [ZMOD 256] := by
  induction i with
  | zero =>
    change (Bpm 62 - Bpm 38) - (Bpm 38 - Bpm 14) ≡ 128 [ZMOD 256]
    have h14 := base14
    have h38 := base38
    have h62 := base62
    unfold Int.ModEq
    omega
  | succ i ih =>
    rw [idx_succ]
    apply Int.ModEq.trans _ ih
    apply Int.modEq_iff_dvd.mpr
    rw [← neg_sub]
    exact dvd_neg.mpr ((show (256:ℤ) ∣ 2^9 by norm_num).trans (third_dvd (idx i)))

theorem diff_zero (i : ℕ) : diff 0 (idx i) ≡ 32 [ZMOD 128] := by
  induction i with
  | zero =>
    change Bpm 38 - Bpm 14 ≡ 32 [ZMOD 128]
    have h14 := base14
    have h38 := base38
    unfold Int.ModEq
    omega
  | succ i ih =>
    rw [idx_succ]
    apply Int.ModEq.trans _ ih
    apply Int.modEq_iff_dvd.mpr
    have h := (second_zero i).of_dvd (show (128:ℤ) ∣ 256 by norm_num)
    have h' := (Int.modEq_iff_dvd.mp h)
    unfold second at h'
    rw [show diff 0 (idx i) - diff 0 (idx i + stride 0) =
      (128 - (diff 0 (idx i + stride 0) - diff 0 (idx i))) - 128 by ring]
    exact dvd_sub h' (dvd_refl 128)

-- The second difference at stride 48 needs one more factor of two
-- than the general grade bound gives.
theorem second_one (i : ℕ) : (2:ℤ)^9 ∣ second 1 (idx i) := by
  have he : second 1 (idx i) =
      4*second 0 (idx i) + 3*(second 0 (idx i+stride 0) - second 0 (idx i)) +
        (second 0 (idx i+stride 0+stride 0) - second 0 (idx i+stride 0)) := by
    unfold second diff stride
    ring_nf
  rw [he]
  have h1 : (128:ℤ) ∣ second 0 (idx i) := by
    have h := (second_zero i).of_dvd (show (128:ℤ) ∣ 256 by norm_num)
    exact h.dvd_iff.mpr dvd_rfl
  have h2 : (2:ℤ)^9 ∣ 4*second 0 (idx i) := by
    exact (show (2:ℤ)^9 ∣ 4*128 by norm_num).trans (mul_dvd_mul dvd_rfl h1)
  exact dvd_add (dvd_add h2 (dvd_mul_of_dvd_right (third_dvd (idx i)) _))
    (third_dvd (idx i+stride 0))

theorem second_high (m i : ℕ) (hm : 0 < m) : (2:ℤ)^(m+8) ∣ second m (idx i) := by
  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with h|h
  · subst m
    exact second_one i
  · exact (pow_dvd_pow _ (by omega)).trans (second_dvd m (idx i))

theorem refine_shift (m i : ℕ) (hm : 0 < m) :
    diff m (idx i) ≡ 3*2^(m+5) [ZMOD 2^(m+7)] := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [diff_succ]
    by_cases h : m = 0
    · subst m
      have h1 := diff_zero i
      have h2 := second_zero i
      unfold Int.ModEq at h1 h2 ⊢
      norm_num
      omega
    have h1 := ih (by omega)
    have h2 := second_high m i (by omega)
    rw [show m+1+5 = m+5+1 by omega, show m+1+7 = m+7+1 by omega,pow_succ (2:ℤ) (m+5)]
    apply Int.modEq_iff_dvd.mpr
    have h3 : (2:ℤ)^(m+7) * 2 ∣ (3*2^(m+5)-diff m (idx i))*2 :=
      mul_dvd_mul h1.dvd dvd_rfl
    rw [← pow_succ] at h3
    rw [show m+7+1 = m+8 by omega] at h3 ⊢
    rw [show 3*(2^(m+5)*2) - (2*diff m (idx i)+second m (idx i)) =
      (3*2^(m+5)-diff m (idx i))*2 - second m (idx i) by ring]
    exact dvd_sub h3 h2



theorem split_bit {a b : ℤ} {s : ℕ} (h : b-a ≡ 2^s [ZMOD 2^(s+1)]) :
    ((2:ℤ)^s ∣ b ↔ (2:ℤ)^s ∣ a) ∧
    ((2:ℤ)^(s+1) ∣ b ↔ (2:ℤ)^s ∣ a ∧ ¬(2:ℤ)^(s+1) ∣ a) := by
  obtain ⟨c,hc⟩ := h.dvd
  rw [pow_succ] at hc ⊢
  have hp : (2:ℤ)^s ≠ 0 := by positivity
  have h1 : (2:ℤ)^s ∣ b ↔ (2:ℤ)^s ∣ a := by
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨d+2*c-1, by linear_combination hc + hd⟩
    · rintro ⟨d,hd⟩
      exact ⟨d+1-2*c, by linear_combination hd - hc⟩
  refine ⟨h1,?_⟩
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨h1.mp ⟨2*d,by rw [hd]; ring⟩,?_⟩
    rintro ⟨e,he⟩
    have hh : (2:ℤ)^s * (1-2*d+2*e-2*c) = 0 := by linear_combination hc + hd - he
    have hh' := (mul_eq_zero.mp hh).resolve_left hp
    omega
  · rintro ⟨⟨d,hd⟩,he⟩
    have hodd : ¬2 ∣ d := by
      rintro ⟨e,he'⟩
      exact he ⟨e, by rw [hd,he']; ring⟩
    have hx : d % 2 = 1 := by rw [Int.dvd_iff_emod_eq_zero] at hodd; omega
    obtain ⟨e,he'⟩ : ∃ e : ℤ, d = 2*e+1 := ⟨d/2, by omega⟩
    refine ⟨e+1-c,?_⟩
    rw [he'] at hd
    linear_combination hd - hc

theorem bit_shift (m i : ℕ) :
    Bpm (idx (i + 2^m)) - Bpm (idx i) ≡ 2^(m+5) [ZMOD 2^(m+5+1)] := by
  rw [show idx (i+2^m) = idx i + stride m by unfold idx stride; ring]
  change diff m (idx i) ≡ _ [ZMOD _]
  cases m with
  | zero => exact (diff_zero i).of_dvd (by norm_num)
  | succ m =>
    apply Int.ModEq.trans ((refine_shift (m+1) i (by omega)).of_dvd
      (pow_dvd_pow _ (by omega)))
    apply Int.modEq_iff_dvd.mpr
    rw [pow_succ]
    exact ⟨-1,by ring⟩



-- The unique high-valuation residue lifts to exactly one of two children.
theorem root (m : ℕ) : ∃ y : ℕ, y < 2^m ∧ (2:ℤ)^(m+5) ∣ Bpm (idx y) ∧
    ∀ i : ℕ, i < 2^m → (2:ℤ)^(m+5) ∣ Bpm (idx i) → i = y := by
  induction m with
  | zero =>
    refine ⟨0,by norm_num,?_,fun i hi _ => by omega⟩
    change (32:ℤ) ∣ Bpm 14
    rw [Int.dvd_iff_emod_eq_zero]
    have h := base14
    omega
  | succ m ih =>
    obtain ⟨y,hy,hv,hu⟩ := ih
    have hp := split_bit (bit_shift m y)
    rw [show m+1+5 = m+5+1 by omega, pow_succ (2:ℕ) m]
    have h1 : ∀ i : ℕ, i < 2^m * 2 → (2:ℤ)^(m+5+1) ∣ Bpm (idx i) →
        i = y ∨ i = y + 2^m := by
      intro i hi hd
      by_cases h : i < 2^m
      · exact Or.inl (hu i h ((pow_dvd_pow _ (by omega)).trans hd))
      · have hi' : i - 2^m < 2^m := by omega
        have hs := split_bit (bit_shift m (i-2^m))
        rw [Nat.sub_add_cancel (le_of_not_gt h)] at hs
        have he := hu _ hi' (hs.2.mp hd).1
        exact Or.inr (by omega)
    by_cases h : (2:ℤ)^(m+5+1) ∣ Bpm (idx y)
    · refine ⟨y,by omega,h,fun i hi hd => ?_⟩
      rcases h1 i hi hd with h'|h'
      · exact h'
      · rw [h'] at hd
        exact False.elim ((hp.2.mp hd).2 h)
    · refine ⟨y+2^m,by omega,hp.2.mpr ⟨hv,h⟩,fun i hi hd => ?_⟩
      rcases h1 i hi hd with h'|h'
      · rw [h'] at hd
        exact False.elim (h hd)
      · exact h'

theorem root_pos (m : ℕ) (hm : 0 < m) {y : ℕ} (hy : (2:ℤ)^(m+5) ∣ Bpm (idx y)) :
    0 < y := by
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h] at hy
  have he : (64:ℤ) ∣ Bpm 14 := (pow_dvd_pow (2:ℤ) (show 6 ≤ m+5 by omega)).trans hy
  rw [Int.dvd_iff_emod_eq_zero] at he
  have h14 := base14
  omega

theorem shift (m i : ℕ) (hm : 0 < m) :
    Bpm (24 * 2 ^ m + 24 * i + 14) ≡ Bpm (idx i) + 3 * 2 ^ (m + 5) [ZMOD 2 ^ (m + 7)] := by
  rw [show 24 * 2 ^ m + 24 * i + 14 = idx i + stride m by unfold idx stride; ring]
  have h := (refine_shift m i hm).add_right (Bpm (idx i))
  unfold diff at h
  rw [sub_add_cancel,add_comm _ (Bpm (idx i))] at h
  exact h



theorem main' : ∀ m : ℕ, 0 < m → ∃ y ∈ Finset.Icc 1 (2 ^ m - 1),
    (∀ i ∈ Finset.Icc 1 (2 ^ m - 1), i ≠ y →
      emultiplicity (2 : ℤ) (Bpm (24 * i + 14)) < emultiplicity (2 : ℤ) (Bpm (24 * y + 14))) ∧
    Bpm (24 * 2 ^ m + 24 * y + 14) ≡ Bpm (24 * y + 14) + 2 ^ (m + 5) [ZMOD 2 ^ (m + 6)] ∧
    (∀ i : ℕ, Bpm (24 * 2 ^ m + 24 * i + 14) ≡
      Bpm (24 * i + 14) + 3 * 2 ^ (m + 5) [ZMOD 2 ^ (m + 7)]) := by
  intro m hm
  obtain ⟨y,hy,hv,hu⟩ := root m
  have hp := root_pos m hm hv
  refine ⟨y,Finset.mem_Icc.mpr ⟨hp,by omega⟩,?_,?_,fun i => shift m i hm⟩
  · intro i hi hne
    have hi' := (Finset.mem_Icc.mp hi).2
    have h1 : ¬ (2:ℤ)^(m+5) ∣ Bpm (idx i) := fun h => hne (hu i (by omega) h)
    exact (emultiplicity_lt_iff_not_dvd.mpr h1).trans_le (le_emultiplicity_of_pow_dvd hv)
  · apply ((shift m y hm).of_dvd (pow_dvd_pow _ (by omega))).trans
    apply Int.modEq_iff_dvd.mpr
    rw [show m+6 = m+5+1 by omega, pow_succ]
    exact ⟨-1,by unfold idx; ring⟩

end OMA.P_mo_334850_c2

theorem OMA.solution : type_of% @OMA.S_mo_334850_c2.main := OMA.P_mo_334850_c2.main'
