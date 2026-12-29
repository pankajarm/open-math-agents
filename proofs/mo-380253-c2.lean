import OMAStatements.S_mo_380253_c2

namespace OMA.P_mo_380253_c2
open OMA.S_mo_380253_c2 Finset
noncomputable section

-- The coefficient change in Gessel and Xin, Section 4, written as
-- a triangular matrix recurrence so no formal substitutions are needed.
def F (k i : ℕ) : ℚ :=
  (k:ℚ) * (3*i+k-1).factorial / ((i.factorial:ℚ) * (2*i+k).factorial)

theorem fStep (k i : ℕ) : F (k+1) (i+1) = F k (i+1) + F (k+3) i := by
  unfold F
  rw [show 3*(i+1)+(k+1)-1=3*i+k+3 by omega,show 3*(i+1)+k-1=3*i+k+2 by omega,
    show 3*i+(k+3)-1=3*i+k+2 by omega, show 2*(i+1)+(k+1)=2*i+k+3 by omega,
    show 2*(i+1)+k=2*i+k+2 by omega, show 2*i+(k+3)=2*i+k+3 by omega,
    Nat.factorial_succ (3*i+k+2),Nat.factorial_succ (2*i+k+2),Nat.factorial_succ i]
  push_cast
  field_simp
  ring

theorem fZero (k : ℕ) (hk : 0 < k) : F k 0 = 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [F,Nat.factorial_succ]
  constructor <;> positivity

theorem fBase (i : ℕ) : F 1 i = T i := by
  unfold F T
  rw [Nat.choose_eq_factorial_div_factorial (by omega),
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial (by omega : i ≤ 3*i))
      (by positivity), show 3*i-i = 2*i by omega, Nat.factorial_succ (2*i)]
  push_cast
  field_simp

def K (i j : ℕ) : ℚ := if j ≤ i then F (3*j+1) (i-j) else 0

@[simp] theorem fZeroSucc (k : ℕ) : F (k+1) 0 = 1 := fZero _ (by omega)

theorem kDiag (i : ℕ) : K i i = 1 := by simp [K,fZeroSucc]

theorem kZero (i : ℕ) : K i 0 = T i := by simp [K,fBase]

theorem kNext (i j : ℕ) :
    K (i+1) (j+1) = K i j + 3*K i (j+1) + 3*K i (j+2) + K i (j+3) := by
  by_cases h : j ≤ i
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    let k := 3*j+1
    have e : K (j+d+1) (j+1) = F (k+3) d := by
      simp [K,k,show 3*(j+1)+1=3*j+1+3 by omega]
    rw [e,show K (j+d) j = F k d by simp [K,k]]
    cases d with
    | zero =>
      simp [K,k,fZeroSucc]
    | succ d =>
      rw [show K (j+(d+1)) (j+1) = F (k+3) d by
        simp [K,k,show 3*(j+1)+1=3*j+1+3 by omega, show j+(d+1)-(j+1)=d by omega]]
      have e1 := fStep k d
      have e2 := fStep (k+1) d
      have e3 := fStep (k+2) d
      rw [show k+2+1=k+3 by omega] at e3
      cases d with
      | zero =>
        simp [K,fZeroSucc] at *
        linear_combination e1 + e2 + e3
      | succ d =>
        rw [show K (j+(d+1+1)) (j+2) = F (k+6) d by
          simp [K,k,show 3*(j+2)+1=3*j+1+6 by omega, show j+(d+1+1)-(j+2)=d by omega]]
        have e4 := fStep (k+3) d
        have e5 := fStep (k+4) d
        cases d with
        | zero =>
          simp [K,fZeroSucc] at *
          linear_combination e1 + e2 + e3 + 2*e4 + e5
        | succ d =>
          rw [show K (j+(d+1+1+1)) (j+3) = F (k+9) d by
            simp [K,k,show 3*(j+3)+1=3*j+1+9 by omega, show j+(d+1+1+1)-(j+3)=d by omega]]
          have e6 := fStep (k+6) d
          linear_combination e1 + e2 + e3 + 2*e4 + e5 + e6
  · simp [K,h,show ¬(j < i) by omega,show ¬(j+2 ≤ i) by omega,show ¬(j+3 ≤ i) by omega]

theorem kFirst (i : ℕ) :
    K (i+1) 0 = K i 0 + 2*K i 1 + K i 2 := by
  have h := fStep 0 i
  rw [show F 0 (i+1)=0 by simp [F],zero_add] at h
  simp only [K,Nat.zero_le,if_true,Nat.sub_zero,mul_zero,zero_add]
  rw [h]
  cases i with
  | zero => simp [fZeroSucc]
  | succ i =>
    have a := fStep 1 i
    have b := fStep 2 i
    cases i with
    | zero => simp [fZeroSucc] at *; linear_combination a+b
    | succ i =>
      have c := fStep 4 i
      simp only [show 1 ≤ i+1+1 by omega,show 2 ≤ i+1+1 by omega,if_true,
        Nat.add_sub_cancel,show i+1+1-2=i by omega]
      linear_combination a+b+c

def D (n : ℕ) (k : ℤ) : ℚ :=
  if 0 ≤ k then (n.choose k.toNat : ℚ) else 0

theorem pascal (n : ℕ) (k : ℤ) : D (n+1) k = D n k + D n (k-1) := by
  rcases lt_trichotomy k 0 with h|h|h
  · unfold D; rw [if_neg h.not_ge, if_neg h.not_ge, if_neg (by omega),zero_add]
  · subst k; simp [D]
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, k = (j:ℤ)+1 := ⟨(k-1).toNat,by omega⟩
    rw [show (j:ℤ)+1-1 = j by omega]
    simp [D,Nat.choose_succ_succ,add_comm,show 0 ≤ (j:ℤ)+1 by omega]

def B (i j : ℕ) : ℚ := if i ≤ 2*j then ((i+j).choose (2*j-i):ℚ) else 0

theorem bForm (i j : ℕ) : B i j = D (i+j) (2*j-i) := by
  unfold B D
  split_ifs <;> first | omega | rfl | (congr 2; omega)

theorem bZero (i : ℕ) : B i 0 = if i = 0 then 1 else 0 := by
  cases i <;> simp [B]

theorem bZero' (i : ℕ) : B 0 i = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp [B]
  | succ i => simp [B,Nat.choose_eq_zero_of_lt (by omega : i+1 < 2*(i+1))]

theorem bNext (i j : ℕ) : B (i+1) (j+1) =
    3*B i j + (if i = 0 then 0 else B (i-1) j) +
    (if j = 0 then 0 else B i (j-1)) - (if i = 0 ∧ j = 0 then 1 else 0) := by
  cases i with
  | zero =>
    cases j with
    | zero => norm_num [B]
    | succ j =>
      cases j with
      | zero => norm_num [B]
      | succ j =>
        simp only [bZero',Nat.add_one_ne_zero,if_false,true_and,if_true,Nat.add_sub_cancel,sub_zero,
          ]
        unfold B
        rw [if_pos (by omega),Nat.choose_eq_zero_of_lt (by omega : 1+(j+1+1+1) < 2*(j+1+1+1)-1)]
        simp
  | succ i =>
    cases j with
    | zero =>
      cases i <;> norm_num [B]
    | succ j =>
      simp only [Nat.add_one_ne_zero,if_false,false_and,Nat.add_sub_cancel,sub_zero,bForm]
      rw [show i+1+1+(j+1+1)=i+j+1+1+1+1 by omega,
        show i+1+(j+1)=i+j+1+1 by omega,show i+(j+1)=i+j+1 by omega,
        show i+1+j=i+j+1 by omega]
      let k : ℤ := 2*j-i
      rw [show 2*((j+1+1:ℕ):ℤ)-(i+1+1:ℕ) = k+2 by unfold k; omega,
        show 2*((j+1:ℕ):ℤ)-(i+1:ℕ) = k+1 by unfold k; omega,
        show 2*((j+1:ℕ):ℤ)-i = k+2 by unfold k; omega,
        show 2*(j:ℤ)-(i+1:ℕ) = k-1 by unfold k; omega]
      rw [pascal (i+j+1+1+1) (k+2), show k+2-1=k+1 by omega,
        pascal (i+j+1+1) (k+2), pascal (i+j+1+1) (k+1), show k+2-1=k+1 by omega,
        show k+1-1=k by omega, pascal (i+j+1) (k+2),pascal (i+j+1) (k+1),pascal (i+j+1) k]
      rw [show k+2-1=k+1 by omega,show k+1-1=k by omega]
      ring

theorem bSym (i j : ℕ) : B i j = B j i := by
  unfold B
  split_ifs
  · rw [add_comm j i,← Nat.choose_symm (by omega : 2*i-j ≤ i+j)]
    rw [show i+j-(2*i-j)=2*j-i by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : i+j < 2*j-i)]
    rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : j+i < 2*i-j)]
    rfl
  · rfl

def U (a b : ℕ) : ℚ :=
  B (a+1) b + 3*B a b +
  (if a = 0 then 0 else 3*B (a-1) b) +
  (if a < 2 then 0 else B (a-2) b) -
  (if b = 0 then (if a = 0 then 2 else if a = 1 then 1 else 0) else 0)

theorem uEdge (b : ℕ) : U 0 b = U b 0 := by
  cases b with
  | zero => rfl
  | succ b =>
    cases b with
    | zero => norm_num [U,B,Nat.choose_eq_zero_of_lt]
    | succ b =>
      cases b with
      | zero => norm_num [U,B,Nat.choose_eq_zero_of_lt]
      | succ b =>
        have h : B 1 (b+1+1+1) = 0 := by
          unfold B
          rw [if_pos (by omega),Nat.choose_eq_zero_of_lt (by omega : 1+(b+1+1+1) < 2*(b+1+1+1)-1)]
          simp
        simp [U,h,bZero,bZero']

theorem uSym (a b : ℕ) : U a b = U b a := by
  cases a with
  | zero => exact uEdge b
  | succ a =>
    cases b with
    | zero => exact (uEdge _).symm
    | succ b =>
      unfold U
      rw [bNext (a+1) b, bNext (b+1) a]
      simp only [Nat.add_one_ne_zero,if_false,false_and, Nat.add_sub_cancel,sub_zero]
      simp only [show ∀ i : ℕ, i+1 < 2 ↔ i=0 by omega,show ∀ i : ℕ, i+1-2=i-1 by omega]
      rw [bSym a b,bSym (a+1) (b+1),bSym (a+1) b,bSym a (b+1),
        bSym (a+1) (b-1),bSym (a-1) (b+1)]
      ring

theorem shift (i r k : ℕ) (hr : i < r) (f : ℕ → ℚ) :
    ∑ a ∈ range r, K i (a+k)*f a =
      ∑ a ∈ range r, (if k ≤ a then K i a * f (a-k) else 0) := by
  have h : ∑ a ∈ range (k+r), (if k ≤ a then K i a*f (a-k) else 0) =
      ∑ a ∈ range r, (if k ≤ a then K i a*f (a-k) else 0) := by
    rw [show k+r=r+k by omega,sum_range_add]
    have e : ∑ a ∈ range k, (if k ≤ r+a then K i (r+a)*f (r+a-k) else 0) = 0 := by
      apply sum_eq_zero
      intro a _
      simp [K,show ¬(r+a ≤ i) by omega]
    rw [e,add_zero]
  rw [← h,sum_range_add]
  have e : ∑ a ∈ range k, (if k ≤ a then K i a*f (a-k) else 0) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [if_neg (not_le.mpr (mem_range.mp ha))]
  rw [e,zero_add]
  apply sum_congr rfl
  intro a _
  rw [if_pos (by omega),Nat.add_sub_cancel_left,add_comm]

theorem multiply (i r b : ℕ) (hr : i+1 < r) :
    ∑ a ∈ range r, K (i+1) a * B a b =
      ∑ a ∈ range r, K i a * U a b := by
  let f := fun a => B (a+1) b
  have g : ∑ a ∈ range r, K (i+1) a * B a b =
      (∑ a ∈ range r, K (i+1) (a+1) * f a) + K (i+1) 0 * B 0 b := by
    rw [← sum_range_succ' (fun a => K (i+1) a * B a b) r, sum_range_succ]
    simp [K,hr.not_ge]
  rw [g,kFirst]
  have k : ∑ a ∈ range r, K (i+1) (a+1) * f a =
      ∑ a ∈ range r, K i a * f a +
      3*(∑ a ∈ range r, K i (a+1)*f a) +
      3*(∑ a ∈ range r, K i (a+2)*f a) +
      ∑ a ∈ range r, K i (a+3)*f a := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rw [kNext]
    ring
  rw [k, shift i r 1 (by omega),shift i r 2 (by omega),shift i r 3 (by omega)]
  let d := fun a : ℕ => if a = 0 then K i a * B 0 b else if a = 1 then
    2*K i a * B 0 b else if a = 2 then K i a * B 0 b else 0
  have edge : (K i 0 + 2*K i 1 + K i 2)*B 0 b = ∑ a ∈ range r, d a := by
    have h : ∑ a ∈ range r, d a = ∑ a ∈ range 3, d a := by
      by_cases h : 3 ≤ r
      · rw [show r=3+(r-3) by omega,sum_range_add]
        simp [d,show ∀ a : ℕ, 3+a ≠ 1 by omega,
          show ∀ a : ℕ, 3+a ≠ 2 by omega]
      · have : r=2 := by omega
        subst r
        simp [d,sum_range_succ,K, show ¬(2 ≤ i) by omega]
    rw [h]
    norm_num [d,sum_range_succ]
    ring
  rw [edge]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  cases a with
  | zero => simp [U,f,d,bZero']; split_ifs <;> ring
  | succ a =>
    cases a with
    | zero => simp [U,f,d,bZero']; split_ifs <;> ring
    | succ a =>
      cases a with
      | zero => simp [U,f,d,bZero']; split_ifs <;> ring
      | succ a =>
        simp [U,f,d,show a+1+1+1-2=a+1 by omega]
        ring

def H (r i j : ℕ) : ℚ :=
  ∑ a ∈ range r, ∑ b ∈ range r, K i a * B a b * K j b

theorem hankelStep (r i j : ℕ) (hi : i+1 < r) (hj : j+1 < r) :
    H r (i+1) j = H r i (j+1) := by
  unfold H
  rw [sum_comm]
  have s : ∑ b ∈ range r, ∑ a ∈ range r, K (i+1) a * B a b * K j b =
      ∑ b ∈ range r, ∑ a ∈ range r, K i a * U a b * K j b := by
    apply sum_congr rfl
    intro b _
    rw [← sum_mul,← sum_mul,multiply i r b hi]
  rw [s,sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [mul_assoc,← mul_sum]
  congr 1
  rw [show ∑ b ∈ range r, U a b * K j b = ∑ b ∈ range r, K j b * U b a by
    apply sum_congr rfl; intro b _; rw [uSym,mul_comm]]
  rw [← multiply j r a hj]
  apply sum_congr rfl
  intro b _
  rw [bSym a b,mul_comm]

theorem extendH (r i j : ℕ) (hi : i < r) (hj : j < r) :
    H (r+1) i j = H r i j := by
  unfold H
  rw [sum_range_succ]
  have a : K i r = 0 := by simp [K,hi.not_ge]
  have b : K j r = 0 := by simp [K,hj.not_ge]
  simp only [a,zero_mul,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro x _
  rw [sum_range_succ,b,mul_zero,add_zero]

theorem hankel (r i j : ℕ) (hi : i < r) (hj : j < r) :
    H r i j = T (i+j) := by
  induction j generalizing i r with
  | zero =>
    unfold H
    have s (a : ℕ) : ∑ b ∈ range r, K i a * B a b * K 0 b =
        K i a * B a 0 := by
      rw [sum_eq_single 0]
      · rw [kDiag,mul_one]
      · intro b _ hb
        simp [K,hb]
      · intro h
        exact (h (mem_range.mpr (by omega))).elim
    simp_rw [s,bZero]
    rw [sum_eq_single 0]
    · simp [kZero]
    · intro b _ hb; simp [hb]
    · intro h; exact (h (mem_range.mpr (by omega))).elim
  | succ j ih =>
    by_cases h : i+1 < r
    · rw [← hankelStep r i j h hj, ih r _ h (by omega),show i+1+j=i+(j+1) by omega]
    · rw [← extendH r i (j+1) hi hj, ← hankelStep (r+1) i j (by omega) (by omega)]
      rw [ih (r+1) (i+1) (by omega) (by omega),show i+1+j=i+(j+1) by omega]

theorem detTree (n : ℕ) :
    (Matrix.of fun i j : Fin n => T (i.val+j.val)).det =
      (Matrix.of fun i j : Fin n => B i.val j.val).det := by
  let L := Matrix.of fun i j : Fin n => K i.val j.val
  let M := Matrix.of fun i j : Fin n => B i.val j.val
  have e : (Matrix.of fun i j : Fin n => T (i.val+j.val)) = L*M*L.transpose := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,L,M,Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun b => (∑ a : Fin n, K i.val a.val * B a.val b) * K j.val b)]
    simp only [sum_mul]
    rw [sum_comm,Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range n, K i.val a * B a b * K j.val b)]
    exact (hankel n i.val j.val i.isLt j.isLt).symm
  have l : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L,kDiag]
    · intro i j h
      exact if_neg (not_le.mpr h)
  rw [e,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,l,one_mul,mul_one]

-- Paths are specified by the times of increases in their height.
theorem stepMem (i j : ℕ) (p : Finset ℤ) :
    p ∈ steps i j ↔ (∀ t ∈ p, -(i:ℤ) ≤ t ∧ t < j) ∧
      (p.card:ℤ) = 2*(j:ℤ)-i := by
  unfold steps
  split_ifs with h
  · rw [mem_powersetCard]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨fun t ht => mem_Ico.mp (a ht),by rw [b,Nat.cast_sub h]; push_cast; ring⟩
    · rintro ⟨a,b⟩
      refine ⟨fun t ht => mem_Ico.mpr (a t ht),?_⟩
      omega
  · simp only [notMem_empty, false_iff]
    rintro ⟨_,b⟩
    omega

theorem stepCount (i j : ℕ) : ((steps i j).card:ℚ) = B i j := by
  unfold steps B
  split_ifs
  · rw [card_powersetCard,Int.card_Ico,show ((j:ℤ)-(-(i:ℤ))).toNat=i+j by omega]
  · simp

theorem start {i j : ℕ} {p : Finset ℤ} (hp : p ∈ steps i j) :
    height i p (-(i:ℤ)) = i := by
  have h : p.filter (fun t => t < -(i:ℤ)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact (((stepMem i j p).mp hp).1 t (mem_filter.mp ht).1).1.not_gt (mem_filter.mp ht).2
  simp [height,h]

theorem finish {i j : ℕ} {p : Finset ℤ} (hp : p ∈ steps i j) :
    height i p j = 2*(j:ℤ) := by
  have h := (stepMem i j p).mp hp
  unfold height
  rw [filter_true_of_mem (fun t ht => (h.1 t ht).2),h.2]
  ring

theorem increase (i : ℕ) (p : Finset ℤ) (t : ℤ) :
    height i p (t+1) = height i p t + if t ∈ p then 1 else 0 := by
  unfold height
  by_cases h : t ∈ p
  · have e : p.filter (fun x => x < t+1) = insert t (p.filter (fun x => x < t)) := by
      ext x
      simp
      by_cases h' : x = t
      · simp [h',h]
      · simp [h', show x ≤ t ↔ x < t by omega]
    rw [e,card_insert_of_notMem (by simp),if_pos h,Nat.cast_add,Nat.cast_one,add_assoc]
  · have e : p.filter (fun x => x < t+1) = p.filter (fun x => x < t) := by
      ext x
      simp
      by_cases h' : x = t
      · simp [h',h]
      · simp [show x ≤ t ↔ x < t by omega]
    rw [e,if_neg h,add_zero]

theorem bounds {i j : ℕ} {p : Finset ℤ} (hp : p ∈ steps i j) (t : ℤ) :
    (i:ℤ) ≤ height i p t ∧ height i p t ≤ 2*(j:ℤ) := by
  have hc := card_filter_le p (fun x => x < t)
  have hc' := (stepMem i j p).mp hp
  unfold height
  omega

abbrev Family (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Finset ℤ)
variable {n : ℕ}

def families (n : ℕ) : Finset (Family n) :=
  univ.sigma (fun s : Equiv.Perm (Fin n) => Fintype.piFinset (fun i => steps i.val (s i).val))
    |>.image (fun p => (p.1,p.2))

theorem inFamilies (f : Family n) :
    f ∈ families n ↔ ∀ i, f.2 i ∈ steps i.val (f.1 i).val := by
  unfold families
  rw [mem_image]
  constructor
  · rintro ⟨⟨s,p⟩,h,rfl⟩
    exact Fintype.mem_piFinset.mp (mem_sigma.mp h).2
  · intro h
    exact ⟨⟨f.1,f.2⟩,mem_sigma.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr h⟩,rfl⟩

def Hit (f : Family n) (t : ℤ) (i j : Fin n) : Prop :=
  i < j ∧ -(i.val:ℤ) ≤ t ∧ t ≤ (f.1 i).val ∧ t ≤ (f.1 j).val ∧
    height i.val (f.2 i) t = height j.val (f.2 j) t

def bad (f : Family n) := ∃ t i j, Hit f t i j

theorem noHit (f : Family n) (hf : f ∈ families n) (hn : ¬bad f) :
    f.1 = 1 ∧ ordered f.2 := by
  have h := (inFamilies f).mp hf
  have r (i j : Fin n) (ij : i < j) (t : ℤ)
      (lo : -(i.val:ℤ) ≤ t) (hi : t ≤ (f.1 i).val) (hj : t ≤ (f.1 j).val) :
      height i.val (f.2 i) t < height j.val (f.2 j) t := by
    obtain ⟨d,rfl⟩ := Int.le.dest lo
    induction d with
    | zero =>
      simp only [Nat.cast_zero,add_zero,start (h i)]
      have a := (bounds (h j) (-(i.val:ℤ))).1
      exact lt_of_lt_of_le (by exact_mod_cast ij) a
    | succ d ih =>
      push_cast at hi hj ⊢
      have lt := ih (by omega) (by omega)
      have ne : height i.val (f.2 i) (-(i.val:ℤ)+(d+1)) ≠
          height j.val (f.2 j) (-(i.val:ℤ)+(d+1)) := by
        intro e
        exact hn ⟨_,i,j,ij,by omega,hi,hj,e⟩
      rw [← add_assoc, increase,increase] at ne ⊢
      split_ifs at * <;> omega
  have e : StrictMono f.1 := by
    intro i j ij
    by_contra! hi
    have a := r i j ij (f.1 j).val (by omega) (by exact_mod_cast hi) le_rfl
    rw [finish (h j)] at a
    have c := (stepMem _ _ _).mp (h i)
    have b : (f.2 i).filter (fun t => ¬ t < ((f.1 j).val:ℤ)) ⊆
        Ico ((f.1 j).val:ℤ) ((f.1 i).val:ℤ) := by
      intro t ht
      obtain ⟨tp,tl⟩ := mem_filter.mp ht
      exact mem_Ico.mpr ⟨le_of_not_gt tl,(c.1 t tp).2⟩
    have m := card_le_card b
    rw [Int.card_Ico] at m
    have g := card_filter_add_card_filter_not (s := f.2 i) (p := fun t => t < ((f.1 j).val:ℤ))
    have hj : (f.1 j).val ≤ (f.1 i).val := hi
    unfold height at a
    omega
  have one : f.1 = 1 := by
    ext i
    exact congrArg Fin.val (congrFun e.eq_id i)
  refine ⟨one,?_⟩
  intro i j ij t lo hi
  apply r i j ij t lo <;> rw [one] <;> simp <;> omega

def joinAt (t : ℤ) (p q : Finset ℤ) :=
  p.filter (fun x => x < t) ∪ q.filter (fun x => t ≤ x)

theorem joinMem (t x : ℤ) (p q : Finset ℤ) :
    x ∈ joinAt t p q ↔ if x < t then x ∈ p else x ∈ q := by
  unfold joinAt
  simp only [mem_union,mem_filter]
  split_ifs <;> grind

theorem joinBefore (t : ℤ) (i : ℕ) (p q : Finset ℤ) (s : ℤ) (hs : s ≤ t) :
    height i (joinAt t p q) s = height i p s := by
  have e : (joinAt t p q).filter (fun x => x < s) = p.filter (fun x => x < s) := by
    ext x
    simp only [mem_filter,joinMem]
    split_ifs <;> grind
  rw [height,height,e]

theorem joinSteps {i j k l : ℕ} {p q : Finset ℤ} (hp : p ∈ steps i j) (hq : q ∈ steps k l)
    (t : ℤ) (lo : -(i:ℤ) ≤ t) (hi : t ≤ l) (e : height i p t = height k q t) :
    joinAt t p q ∈ steps i l := by
  obtain ⟨h,pn⟩ := (stepMem _ _ _).mp hp
  obtain ⟨g,qn⟩ := (stepMem _ _ _).mp hq
  apply (stepMem _ _ _).mpr
  constructor
  · intro x hx
    rw [joinMem] at hx
    split_ifs at hx with h'
    · have a := h x hx
      omega
    · have a := g x hx
      omega
  · have d : Disjoint (p.filter (fun x => x < t)) (q.filter (fun x => t ≤ x)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (mem_filter.mp hx).2.not_ge (mem_filter.mp hy).2
    unfold joinAt
    rw [card_union_of_disjoint d]
    have a := card_filter_add_card_filter_not (s := q) (p := fun x => x < t)
    simp only [not_lt] at a
    unfold height at e
    omega

theorem joinTwice (t : ℤ) (p q : Finset ℤ) :
    joinAt t (joinAt t p q) (joinAt t q p) = p := by
  ext x
  simp only [joinMem]
  split_ifs <;> rfl

def Earliest (f : Family n) (x : ℤ × Fin n × Fin n) : Prop :=
  Hit f x.1 x.2.1 x.2.2 ∧ ∀ t < x.1, ∀ i j, ¬Hit f t i j

theorem hasFirst (f : Family n) (h : bad f) : ∃ x, Earliest f x := by
  classical
  let s := (Icc (-(n:ℤ)) n).filter (fun t => ∃ i j, Hit f t i j)
  have hc {t i j} (ht : Hit f t i j) : t ∈ s := by
    have a := ht.2.1
    have b := ht.2.2.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,i,j,ht⟩
  have ne : s.Nonempty := by
    obtain ⟨t,i,j,h⟩ := h
    exact ⟨t,hc h⟩
  obtain ⟨_,i,j,e⟩ := mem_filter.mp (min'_mem s ne)
  exact ⟨(s.min' ne,i,j),e,fun _ ht _ _ h => ht.not_ge (min'_le s _ (hc h))⟩

def cut (x : ℤ × Fin n × Fin n) (f : Family n) : Family n :=
  (f.1 * Equiv.swap x.2.1 x.2.2, fun i => joinAt x.1 (f.2 i) (f.2 (Equiv.swap x.2.1 x.2.2 i)))

theorem cutValid (x : ℤ × Fin n × Fin n) (f : Family n) (hf : f ∈ families n)
    (h : Earliest f x) : cut x f ∈ families n := by
  obtain ⟨t,i,j⟩ := x
  obtain ⟨⟨lt,lo,hi,hj,e⟩,_⟩ := h
  dsimp at lt lo hi hj e
  have a := (inFamilies f).mp hf
  apply (inFamilies _).mpr
  intro k
  change joinAt t (f.2 k) (f.2 (Equiv.swap i j k)) ∈ steps k.val (f.1 (Equiv.swap i j k)).val
  by_cases u : k = i
  · subst k
    rw [Equiv.swap_apply_left]
    exact joinSteps (a i) (a j) t lo hj e
  by_cases v : k = j
  · subst k
    rw [Equiv.swap_apply_right]
    exact joinSteps (a j) (a i) t (by omega) hi e.symm
  rw [Equiv.swap_apply_of_ne_of_ne u v]
  have eq : joinAt t (f.2 k) (f.2 k) = f.2 k := by ext; simp [joinMem]
  rw [eq]
  exact a k

theorem cutHit (x : ℤ × Fin n × Fin n) (f : Family n) (h : Earliest f x)
    (t : ℤ) (ht : t ≤ x.1) (i j : Fin n) :
    Hit (cut x f) t i j ↔ Hit f t i j := by
  obtain ⟨s,a,b⟩ := x
  obtain ⟨⟨_,_,ha,hb,_⟩,_⟩ := h
  dsimp at ha hb ht
  have r (k : Fin n) : t ≤ ((f.1 (Equiv.swap a b k)).val:ℤ) ↔ t ≤ (f.1 k).val := by
    by_cases e : k=a
    · subst k; rw [Equiv.swap_apply_left]; omega
    by_cases e' : k=b
    · subst k; rw [Equiv.swap_apply_right]; omega
    rw [Equiv.swap_apply_of_ne_of_ne e e']
  unfold Hit
  simp only [cut,Equiv.Perm.mul_apply,joinBefore _ _ _ _ _ ht,r]

theorem cutFirst (x : ℤ × Fin n × Fin n) (f : Family n) (h : Earliest f x) :
    Earliest (cut x f) = Earliest f := by
  funext z
  apply propext
  have he : Earliest (cut x f) x :=
    ⟨(cutHit x f h _ le_rfl _ _).mpr h.1,
      fun t ht i j hf => h.2 t ht i j ((cutHit x f h t ht.le i j).mp hf)⟩
  constructor
  · intro g
    have le : z.1 ≤ x.1 := le_of_not_gt fun lt => g.2 x.1 lt _ _ he.1
    exact ⟨(cutHit x f h _ le _ _).mp g.1,
      fun t ht i j hf => g.2 t ht i j ((cutHit x f h t (ht.le.trans le) i j).mpr hf)⟩
  · intro g
    have le : z.1 ≤ x.1 := le_of_not_gt fun lt => g.2 x.1 lt _ _ h.1
    exact ⟨(cutHit x f h _ le _ _).mpr g.1,
      fun t ht i j hf => g.2 t ht i j ((cutHit x f h t (ht.le.trans le) i j).mp hf)⟩

theorem cutTwice (x : ℤ × Fin n × Fin n) (f : Family n) :
    cut x (cut x f) = f := by
  apply Prod.ext
  · ext i
    simp [cut]
  · funext i
    simp [cut,joinTwice]

def weight (f : Family n) : ℚ := (Equiv.Perm.sign f.1 : ℤ)

theorem cutWeight (x : ℤ × Fin n × Fin n) (f : Family n) (h : Earliest f x) :
    weight f + weight (cut x f) = 0 := by
  have ne := h.1.1.ne
  simp [weight,cut,Equiv.Perm.sign_swap ne]

open Classical in
theorem discard : ∑ f ∈ (families n).filter bad, weight f = 0 := by
  classical
  let pick := fun f : Family n => fun h : bad f => Classical.choose (hasFirst f h)
  let r := fun f : Family n => fun h : f ∈ (families n).filter bad =>
    cut (pick f (mem_filter.mp h).2) f
  have hp (f : Family n) (h : bad f) : Earliest f (pick f h) :=
    Classical.choose_spec (hasFirst f h)
  have hg (f : Family n) (h : f ∈ (families n).filter bad) :
      r f h ∈ (families n).filter bad := by
    obtain ⟨hf,hb⟩ := mem_filter.mp h
    have a := hp f hb
    exact mem_filter.mpr ⟨cutValid _ f hf a, ⟨_,_,_,(cutHit _ f a _ le_rfl _ _).mpr a.1⟩⟩
  refine sum_involution r (fun f h => cutWeight _ _ (hp f (mem_filter.mp h).2)) ?_ hg ?_
  · intro f h _
    have a := hp f (mem_filter.mp h).2
    intro e
    have t := congrArg Prod.fst e
    change f.1 * Equiv.swap _ _ = f.1 at t
    have ne := a.1.1.ne
    have u := congrArg (fun s : Equiv.Perm (Fin n) => s (pick f (mem_filter.mp h).2).2.1) t
    simp at u
    exact ne u.symm
  · intro f h
    have a := hp f (mem_filter.mp h).2
    have e : Earliest (r f h) = Earliest f := cutFirst _ f a
    have eq : pick (r f h) (mem_filter.mp (hg f h)).2 = pick f (mem_filter.mp h).2 := by
      unfold pick
      have k := congrArg (fun p : (ℤ × Fin n × Fin n) → Prop =>
        if h0 : ∃ x, p x then Classical.choose h0 else (pick f (mem_filter.mp h).2)) e
      rw [dif_pos (hasFirst _ (mem_filter.mp (hg f h)).2),dif_pos (hasFirst _ (mem_filter.mp h).2)] at k
      exact k
    change cut (pick (r f h) (mem_filter.mp (hg f h)).2) (r f h) = f
    rw [eq]
    exact cutTwice _ f

def paths (n : ℕ) : Finset (Fin n → Finset ℤ) := by
  classical
  exact (Fintype.piFinset (fun i : Fin n => steps i.val i.val)).filter ordered

theorem inPaths (p : Fin n → Finset ℤ) :
    p ∈ paths n ↔ (∀ i, p i ∈ steps i.val i.val) ∧ ordered p := by
  classical
  simp [paths,Fintype.mem_piFinset]

theorem detPaths (n : ℕ) :
    (Matrix.of fun i j : Fin n => B i.val j.val).det = (paths n).card := by
  classical
  let s := fun σ : Equiv.Perm (Fin n) => Fintype.piFinset (fun i => steps i.val (σ i).val)
  have e : (Matrix.of fun i j : Fin n => B i.val j.val).det =
      ∑ f ∈ families n, weight f := by
    rw [← Matrix.det_transpose,Matrix.det_apply']
    unfold families
    rw [sum_image (by rintro ⟨a,p⟩ _ ⟨b,q⟩ _ h; cases h; rfl),sum_sigma]
    apply sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply,Matrix.of_apply, ← stepCount, weight, sum_const,nsmul_eq_mul]
    rw [Fintype.card_piFinset]
    push_cast
    ring
  rw [e,← sum_filter_add_sum_filter_not (families n) bad,discard,zero_add]
  have h : (families n).filter (fun f => ¬bad f) =
      (paths n).image (fun p => (1,p)) := by
    ext f
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hf,hn⟩
      obtain ⟨he,ho⟩ := noHit _ hf hn
      have hsteps := (inFamilies f).mp hf
      rw [he] at hsteps
      exact ⟨f.2,(inPaths _).mpr ⟨hsteps,ho⟩,Prod.ext he.symm rfl⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨h,ho⟩ := (inPaths _).mp hp
      refine ⟨(inFamilies _).mpr h,?_⟩
      rintro ⟨t,i,j,lt,lo,hi,_,eq⟩
      exact (ho i j lt t lo hi).ne eq
  rw [h,sum_image (by intros a _ b _ eq; exact congrArg Prod.snd eq)]
  simp [weight]

-- Low coordinates lie in the first half of the box. The only data
-- needed are the missing cubes with two low coordinates and one high.
abbrev I (n : ℕ) := Fin (2*n)
def low (x : I n) := x.val < n

theorem revLow (x : I n) : low (rev x) ↔ ¬ low x := by
  unfold low rev
  simp [Fin.val_rev]
  omega

theorem revRev (x : I n) : rev (rev x) = x := by simp [rev]

theorem revOrder {x y : I n} (h : x ≤ y) : rev y ≤ rev x := by
  change x.val ≤ y.val at h
  simp [rev,Fin.le_iff_val_le_val,Fin.val_rev]
  omega

theorem revBelow {x y : I n} (h : low x) (g : low y) : x < rev y := by
  simp [rev,Fin.lt_def,Fin.val_rev]
  unfold low at *
  omega

def inside (d : I n → I n → I n → Prop) (x y z : I n) : Prop := by
  classical
  exact if low x then
    if low y then if low z then True else ¬d x y (rev z)
    else if low z then ¬d z x (rev y) else d (rev z) (rev y) x
  else if low y then if low z then ¬d y z (rev x) else d (rev x) (rev z) y
    else if low z then d (rev y) (rev x) z else False

def good (d : I n → I n → I n → Prop) : Prop :=
  (∀ a b u, d a b u → low a ∧ low b ∧ low u ∧ u < a ∧ u < b) ∧
  ∀ a b u, d a b u → ∀ x y v, low x → low y → a ≤ x → b ≤ y → v ≤ u → d x y v

theorem rotate (d : I n → I n → I n → Prop) (x y z : I n) :
    inside d x y z ↔ inside d y z x := by
  unfold inside
  split_ifs <;> simp

theorem dual (d : I n → I n → I n → Prop) (x y z : I n) :
    inside d x y z ↔ ¬inside d (rev y) (rev x) (rev z) := by
  by_cases a : low x <;> by_cases b : low y <;> by_cases c : low z <;>
    simp [inside,revLow,revRev,a,b,c]

theorem insideDown (d : I n → I n → I n → Prop) (hd : good d)
    (x y z w : I n) (he : w ≤ x) (h : inside d x y z) : inside d w y z := by
  have l : low x → low w := by change w.val ≤ x.val at he; unfold low; omega
  have r := revOrder he
  by_cases lx : low x
  · have lw := l lx
    by_cases ly : low y <;> by_cases lz : low z <;>
      simp only [inside,if_pos lx,if_pos lw,ly,lz,if_true,if_false] at h ⊢
    · exact fun e => h (hd.2 _ _ _ e x y _ lx ly he le_rfl le_rfl)
    · exact fun e => h (hd.2 _ _ _ e z x _ lz lx le_rfl he le_rfl)
    · exact hd.2 _ _ _ h _ _ _ ((revLow _).mpr lz) ((revLow _).mpr ly) le_rfl le_rfl he
  · by_cases lw : low w
    · by_cases ly : low y <;> by_cases lz : low z <;>
        simp only [inside,lx,lw,ly,lz,if_false,if_true] at h ⊢
      · intro e
        exact ((hd.1 _ _ _ h).2.2).2.2.not_ge ((hd.1 _ _ _ e).2.2).2.2.le
      · intro e
        exact ((hd.1 _ _ _ h).2.2).2.1.not_ge ((hd.1 _ _ _ e).2.2).2.1.le
    · by_cases ly : low y <;> by_cases lz : low z <;>
        simp only [inside,lx,lw,ly,lz,if_false,if_true] at h ⊢
      · exact fun e => h (hd.2 _ _ _ e _ _ _ ly lz le_rfl le_rfl r)
      · exact hd.2 _ _ _ h _ _ _ ((revLow _).mpr lw) ((revLow _).mpr lz) r le_rfl le_rfl
      · exact hd.2 _ _ _ h _ _ _ ((revLow _).mpr ly) ((revLow _).mpr lw) le_rfl r le_rfl

def missing (C : Finset (Cube n)) (a b u : I n) : Prop :=
  low a ∧ low b ∧ low u ∧ (a,b,rev u) ∉ C

theorem lower (C : Finset (Cube n)) (h : partition C) (a b c : I n)
    (_ha : low a) (hb : b ≤ rev a) (hc : low c) : (a,b,c) ∈ C := by
  by_contra e
  have hh : (rev b,rev a,rev c) ∈ C := by by_contra g; exact e ((h.2.2 a b c).mpr g)
  exact e (h.1 _ hh _ ⟨by simpa [revRev] using revOrder hb,hb,(revBelow hc hc).le⟩)

theorem missingGood (C : Finset (Cube n)) (h : partition C) : good (missing C) := by
  constructor
  · intro a b u hd
    obtain ⟨ha,hb,hu,e⟩ := hd
    refine ⟨ha,hb,hu,?_,?_⟩
    · by_contra! le
      have hh : (rev u,a,b) ∈ C := by
        by_contra g
        have w : (rev a,u,rev b) ∈ C := by
          by_contra k
          exact g ((h.2.2 _ _ _).mpr (by rw [revRev]; exact k))
        exact g (h.1 _ w _ ⟨revOrder le,le,(revBelow hb hb).le⟩)
      exact e ((h.2.1 (rev u) a b).mp hh)
    · by_contra! le
      exact e ((h.2.1 a b (rev u)).mpr
        (lower C h b (rev u) a hb (revOrder le) ha))
  · intro a b u hd x y v hx hy ax by' vu
    exact ⟨hx,hy,by have := hd.2.2.1; change v.val ≤ u.val at vu; unfold low at *; omega,
      fun e => hd.2.2.2 (h.1 _ e _ ⟨ax,by',revOrder vu⟩)⟩

theorem recovers (C : Finset (Cube n)) (h : partition C) (x y z : I n) :
    inside (missing C) x y z ↔ (x,y,z) ∈ C := by
  have r := h.2.1 x y z
  have s := h.2.1 y z x
  have t := h.2.2 x y z
  have u := h.2.1 (rev y) (rev x) (rev z)
  have v := h.2.1 (rev x) (rev z) (rev y)
  by_cases a : low x <;> by_cases b : low y <;> by_cases c : low z <;>
    simp only [inside, missing, revLow, revRev, a,b,c, if_true, if_false, not_true_eq_false,
      not_false_eq_true,true_and,not_not]
  · exact iff_true_intro (lower C h x y z a (revBelow b a).le c) |>.symm
  · exact (r.trans s).symm
  · rw [t,u,v]
  · exact r.symm
  · rw [t,u]
  · exact t.symm
  · rw [t]
    exact iff_false_intro (not_not.mpr (lower C h (rev y) (rev x) (rev z)
      ((revLow _).mpr b) (revBelow ((revLow _).mpr a) ((revLow _).mpr b)).le
      ((revLow _).mpr c))) |>.symm

def stack (d : I n → I n → I n → Prop) : Finset (Cube n) := by
  classical
  exact univ.filter (fun p => inside d p.1 p.2.1 p.2.2)

theorem inStack (d : I n → I n → I n → Prop) (x y z : I n) :
    (x,y,z) ∈ stack d ↔ inside d x y z := by simp [stack]

theorem stackGood (d : I n → I n → I n → Prop) (hd : good d) :
    partition (stack d) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y,z⟩ hp ⟨a,b,c⟩ ⟨l,m,r⟩
    rw [inStack] at hp ⊢
    have x' := insideDown d hd x y z a l hp
    have y' := insideDown d hd y z a b m ((rotate d _ _ _).mp x')
    have z' := insideDown d hd z a b c r ((rotate d _ _ _).mp y')
    exact (rotate d _ _ _).mp z'
  · intro x y z
    rw [inStack,inStack,rotate]
  · intro x y z
    rw [inStack,inStack,dual]

theorem missingStack (d : I n → I n → I n → Prop) (hd : good d) :
    missing (stack d) = d := by
  funext a b u
  apply propext
  unfold missing
  rw [inStack]
  constructor
  · rintro ⟨ha,hb,hu,e⟩
    simpa [inside,ha,hb,revLow,hu,revRev] using e
  · intro h
    obtain ⟨ha,hb,hu,_⟩ := hd.1 a b u h
    exact ⟨ha,hb,hu,by simpa [inside,ha,hb,revLow,hu,revRev]⟩

-- The nested squares have side i = n-1-u. Their positive coordinates
-- a,b are distances n-x,n-y from the central edges. The axes belong
-- to the closed region, including when i is zero.
def cell (d : I n → I n → I n → Prop) (i : Fin n) (a b : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a ≤ i.val ∧ b ≤ i.val ∧
    (a = 0 ∨ b = 0 ∨ ∃ x y u : I n, (x.val:ℤ)+a = n ∧ (y.val:ℤ)+b = n ∧
      u.val+i.val+1 = n ∧ d x y u)

theorem cellDown (d : I n → I n → I n → Prop) (hd : good d)
    (i j : Fin n) (a b c e : ℤ) (ij : i ≤ j) (hc : 0 ≤ c) (he : 0 ≤ e)
    (ca : c ≤ a) (eb : e ≤ b) (h : cell d i a b) : cell d j c e := by
  obtain ⟨_,_,ha,hb,h⟩ := h
  change i.val ≤ j.val at ij
  refine ⟨hc,he,by omega,by omega,?_⟩
  by_cases c0 : c = 0
  · exact Or.inl c0
  by_cases e0 : e = 0
  · exact Or.inr (Or.inl e0)
  obtain ⟨x,y,u,hx,hy,hu,w⟩ := h.resolve_left (by omega) |>.resolve_left (by omega)
  let x' : I n := ⟨n-c.toNat,by omega⟩
  let y' : I n := ⟨n-e.toNat,by omega⟩
  let u' : I n := ⟨n-j.val-1,by omega⟩
  refine Or.inr (Or.inr ⟨x',y',u',?_,?_,?_,hd.2 _ _ _ w x' y' u' ?_ ?_ ?_ ?_ ?_⟩)
  all_goals simp only [low,Fin.le_iff_val_le_val,x',y',u']; omega

theorem cellAxis (d : I n → I n → I n → Prop) (i : Fin n) (t : ℤ)
    (lo : -(i.val:ℤ) ≤ t) (hi : t ≤ i.val) : cell d i (max 0 t) (max 0 t-t) := by
  unfold cell
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  by_cases h : 0 ≤ t
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

open Classical in
def sectionAt (d : I n → I n → I n → Prop) (i : Fin n) (t : ℤ) :=
  (Icc 0 (i.val:ℤ)).filter (fun a => cell d i a (a-t))

open Classical in
theorem sectionMem (d : I n → I n → I n → Prop) (i : Fin n) (t a : ℤ) :
    a ∈ sectionAt d i t ↔ cell d i a (a-t) := by
  unfold sectionAt
  rw [mem_filter,mem_Icc]
  exact ⟨fun h => h.2,fun h => ⟨⟨h.1,h.2.2.1⟩,h⟩⟩

def boundary (d : I n → I n → I n → Prop) (i : Fin n) (t : ℤ) : ℤ :=
  if h : (sectionAt d i t).Nonempty then (sectionAt d i t).max' h else 0

theorem boundCell (d : I n → I n → I n → Prop) (i : Fin n) (t : ℤ)
    (lo : -(i.val:ℤ) ≤ t) (hi : t ≤ i.val) :
    cell d i (boundary d i t) (boundary d i t-t) := by
  have h : (sectionAt d i t).Nonempty := ⟨_,(sectionMem _ _ _ _).mpr (cellAxis d i t lo hi)⟩
  rw [boundary,dif_pos h]
  exact (sectionMem _ _ _ _).mp (max'_mem _ h)

theorem boundMax (d : I n → I n → I n → Prop) (i : Fin n) (t a : ℤ)
    (h : cell d i a (a-t)) : a ≤ boundary d i t := by
  have hm := (sectionMem _ _ _ _).mpr h
  rw [boundary,dif_pos (show (sectionAt d i t).Nonempty from ⟨_,hm⟩)]
  exact le_max' _ _ hm

theorem boundaryStep (d : I n → I n → I n → Prop) (hd : good d)
    (i : Fin n) (t : ℤ) (lo : -(i.val:ℤ) ≤ t) (hi : t < i.val) :
    boundary d i t ≤ boundary d i (t+1) ∧ boundary d i (t+1) ≤ boundary d i t+1 := by
  have a := boundCell d i t lo hi.le
  have b := boundCell d i (t+1) (by omega) (by omega)
  constructor
  · by_cases h : boundary d i t = t
    · have := boundMax d i (t+1) _ (cellAxis d i _ (by omega) (by omega))
      omega
    · apply boundMax
      exact cellDown d hd i i _ _ _ _ le_rfl a.1 (by have := a.2.1; omega)
        le_rfl (by omega) a
  · by_cases h : boundary d i (t+1) = 0
    · have := a.1; omega
    · have g := boundMax d i t (boundary d i (t+1)-1) (cellDown d hd i i _ _ _ _
        le_rfl (by have := b.1; omega) (by have := b.2.1; omega) (by omega) (by omega) b)
      omega

def toPath (d : I n → I n → I n → Prop) (i : Fin n) : Finset ℤ :=
  (Ico (-(i.val:ℤ)) i.val).filter (fun t => boundary d i (t+1) = boundary d i t+1)

theorem pathHeight (d : I n → I n → I n → Prop) (hd : good d)
    (i : Fin n) (t : ℤ) (lo : -(i.val:ℤ) ≤ t) (hi : t ≤ i.val) :
    height i.val (toPath d i) t = i.val + boundary d i t := by
  obtain ⟨k,rfl⟩ := Int.le.dest lo
  induction k with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    have h : (toPath d i).filter (fun s => s < -(i.val:ℤ)) = ∅ := by
      ext s
      simp [toPath]
      omega
    have a := boundCell d i (-(i.val:ℤ)) le_rfl (by omega)
    have b := (a.2.2).2.1
    have c := a.1
    simp [height,h,show boundary d i (-(i.val:ℤ)) = 0 by omega]
  | succ k ih =>
    push_cast at hi ⊢
    rw [← add_assoc,increase,ih (by omega) (by omega)]
    have h := boundaryStep d hd i (-(i.val:ℤ)+k) (by omega) (by omega)
    unfold toPath
    simp only [mem_filter,mem_Ico]
    split_ifs <;> omega

theorem pathValid (d : I n → I n → I n → Prop) (hd : good d) : toPath d ∈ paths n := by
  apply (inPaths _).mpr
  constructor
  · intro i
    apply (stepMem _ _ _).mpr
    constructor
    · intro t ht
      exact mem_Ico.mp (mem_filter.mp ht).1
    · have a := pathHeight d hd i i.val (by omega) le_rfl
      have b := boundCell d i i.val (by omega) le_rfl
      have h : (toPath d i).filter (fun t => t < (i.val:ℤ)) = toPath d i :=
        filter_true_of_mem (fun t ht => (mem_Ico.mp (mem_filter.mp ht).1).2)
      rw [height,h] at a
      have := b.2.1
      have := b.2.2.1
      omega
  · intro i j lt t lo hi
    change i.val < j.val at lt
    have a := boundCell d i t lo hi
    have g := cellDown d hd i j _ _ _ _ lt.le a.1 a.2.1 le_rfl le_rfl a
    have h := boundMax d j t _ g
    rw [pathHeight d hd i t lo hi,pathHeight d hd j t (by omega) (by omega)]
    omega

def fromPath (p : Fin n → Finset ℤ) (x y u : I n) : Prop :=
  low x ∧ low y ∧ low u ∧ u < x ∧ u < y ∧
    ∃ i : Fin n, u.val+i.val+1=n ∧
      (i.val:ℤ)+n-x.val ≤ height i.val (p i) ((y.val:ℤ)-x.val)

theorem slope (i : ℕ) (p : Finset ℤ) (s t : ℤ) (h : s ≤ t) :
    height i p s ≤ height i p t ∧ height i p t ≤ height i p s + (t-s) := by
  obtain ⟨k,rfl⟩ := Int.le.dest h
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc,increase]
    split_ifs <;> omega

theorem fromGood (p : Fin n → Finset ℤ) (hp : p ∈ paths n) : good (fromPath p) := by
  obtain ⟨hs,ho⟩ := (inPaths p).mp hp
  constructor
  · intro a b u h
    exact ⟨h.1,h.2.1,h.2.2.1,(h.2.2).2.1,(h.2.2).2.2.1⟩
  · rintro a b u ⟨ha,hb,hu,ua,ub,i,hi,e⟩ x y v hx hy ax by' vu
    change v.val ≤ u.val at vu
    change a.val ≤ x.val at ax
    change b.val ≤ y.val at by'
    change u.val < a.val at ua
    change u.val < b.val at ub
    unfold low at ha hb
    let j : Fin n := ⟨n-v.val-1,by omega⟩
    refine ⟨hx,hy,by unfold low at *; omega,by change v.val < x.val; omega,
      by change v.val < y.val; omega,j,by dsimp [j]; omega,?_⟩
    have hj : i.val ≤ j.val := by dsimp [j]; omega
    have le : height i.val (p i) ((b.val:ℤ)-a.val) + (j.val:ℤ)-i.val ≤
        height j.val (p j) ((b.val:ℤ)-a.val) := by
      -- Compare successive levels. Each strict separation adds one.
      have g (k : Fin n) (hk : i.val ≤ k.val) :
          height i.val (p i) ((b.val:ℤ)-a.val) + (k.val:ℤ)-i.val ≤
            height k.val (p k) ((b.val:ℤ)-a.val) := by
        induction k using WellFoundedLT.induction with
        | ind k ih =>
          by_cases h : i.val = k.val
          · have q : i = k := Fin.ext h
            subst k
            omega
          · let l : Fin n := ⟨k.val-1,by omega⟩
            have h1 : l.val < k.val := by dsimp [l]; omega
            have h2 : i.val ≤ l.val := by dsimp [l]; omega
            have he := ih l h1 h2
            have sep := ho l k h1 ((b.val:ℤ)-a.val) (by omega) (by omega)
            dsimp [l] at he sep
            omega
      exact g j hj
    rcases le_total ((b.val:ℤ)-a.val) ((y.val:ℤ)-x.val) with lt|lt
    · have := (slope j.val (p j) _ _ lt).1
      omega
    · have := (slope j.val (p j) _ _ lt).2
      omega

theorem fromTo (d : I n → I n → I n → Prop) (hd : good d) :
    fromPath (toPath d) = d := by
  funext x y u
  apply propext
  constructor
  · rintro ⟨lx,ly,lu,ux,uy,i,hi,g⟩
    change u.val < x.val at ux
    change u.val < y.val at uy
    unfold low at lx ly
    let t := (y.val:ℤ)-x.val
    have lo : -(i.val:ℤ) ≤ t := by unfold t; omega
    have high : t ≤ i.val := by unfold t; omega
    rw [pathHeight d hd i _ lo high] at g
    have a := boundCell d i t lo high
    have b := cellDown d hd i i _ _ ((n:ℤ)-x.val) ((n:ℤ)-y.val) le_rfl
      (by omega) (by omega) (by omega) (by unfold t at *; omega) a
    obtain ⟨x',y',u',hx,hy,hu,w⟩ := (b.2.2).2.2.resolve_left (by omega) |>.resolve_left (by omega)
    have ex : x'=x := Fin.ext (by omega)
    have ey : y'=y := Fin.ext (by omega)
    have eu : u'=u := Fin.ext (by omega)
    rwa [ex,ey,eu] at w
  · intro h
    obtain ⟨lx,ly,lu,ux,uy⟩ := hd.1 _ _ _ h
    change u.val < x.val at ux
    change u.val < y.val at uy
    unfold low at lu
    let i : Fin n := ⟨n-u.val-1,by omega⟩
    have hi : u.val+i.val+1=n := by dsimp [i]; omega
    refine ⟨lx,ly,lu,ux,uy,i,hi,?_⟩
    unfold low at lx ly
    rw [pathHeight d hd i _ (by omega) (by omega)]
    have e := boundMax d i ((y.val:ℤ)-x.val) ((n:ℤ)-x.val)
      ⟨by omega,by omega,by omega,by omega,Or.inr (Or.inr ⟨x,y,u,by omega,by omega,hi,h⟩)⟩
    omega

theorem backHeight (p : Fin n → Finset ℤ) (hp : p ∈ paths n)
    (i : Fin n) (t : ℤ) (lo : -(i.val:ℤ) ≤ t) (hi : t ≤ i.val) :
    (i.val:ℤ) + boundary (fromPath p) i t = height i.val (p i) t := by
  let a := height i.val (p i) t - i.val
  let b := a-t
  have hs := (inPaths p).mp hp |>.1 i
  have h1 := (slope i.val (p i) _ _ lo).2
  have h2 := (slope i.val (p i) _ _ hi).2
  rw [start hs] at h1
  rw [finish hs] at h2
  have h3 := bounds hs t
  have ac : 0 ≤ a := by unfold a; omega
  have bc : 0 ≤ b := by unfold b a; omega
  have aa : a ≤ i.val := by unfold a; omega
  have bb : b ≤ i.val := by unfold b a; omega
  have g : cell (fromPath p) i a b := by
    refine ⟨ac,bc,aa,bb,?_⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    by_cases hb : b = 0
    · exact Or.inr (Or.inl hb)
    let x : I n := ⟨n-a.toNat,by omega⟩
    let y : I n := ⟨n-b.toNat,by omega⟩
    let u : I n := ⟨n-i.val-1,by omega⟩
    refine Or.inr (Or.inr ⟨x,y,u,?_,?_,?_,?_,?_,?_,?_,?_,i,?_,?_⟩)
    all_goals simp only [x,y,u,low,Fin.lt_def]
    all_goals first | omega | (rw [show ((n-b.toNat:ℕ):ℤ) - (n-a.toNat:ℕ) = t by unfold b; omega]; unfold a; omega)
  have l := boundMax (fromPath p) i t a g
  have r : boundary (fromPath p) i t ≤ a := by
    let c := boundary (fromPath p) i t
    obtain ⟨_,_,_,_,e⟩ := boundCell (fromPath p) i t lo hi
    rcases e with e | e | ⟨x,y,u,hx,hy,hu,_,_,_,_,_,j,hj,w⟩
    · omega
    · unfold b at bc
      omega
    · have q : j = i := Fin.ext (by omega)
      subst j
      rw [show (y.val:ℤ)-x.val=t by omega] at w
      unfold a
      omega
  unfold a at l r
  omega

theorem toFrom (p : Fin n → Finset ℤ) (hp : p ∈ paths n) : toPath (fromPath p) = p := by
  funext i
  ext t
  have hs := (inPaths p).mp hp |>.1 i
  have g := (stepMem _ _ _).mp hs
  rw [toPath,mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨lo,hi⟩,e⟩
    have a := backHeight p hp i t lo hi.le
    have b := backHeight p hp i (t+1) (by omega) (by omega)
    rw [increase] at b
    split_ifs at b <;> first | assumption | omega
  · intro h
    obtain ⟨lo,hi⟩ := g.1 t h
    have a := backHeight p hp i t lo hi.le
    have b := backHeight p hp i (t+1) (by omega) (by omega)
    rw [increase,if_pos h] at b
    exact ⟨⟨lo,hi⟩,by omega⟩

open Classical in
theorem count (n : ℕ) :
    (paths n).card = ((univ : Finset (Cube n)).powerset.filter partition).card := by
  refine card_bij (fun p _ => stack (fromPath p)) ?_ ?_ ?_
  · intro p h
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),stackGood _ (fromGood p h)⟩
  · intro p hp q hq eq
    have h := congrArg missing eq
    rw [missingStack _ (fromGood p hp),missingStack _ (fromGood q hq)] at h
    rw [← toFrom p hp,← toFrom q hq,h]
  · intro C h
    have hc := (mem_filter.mp h).2
    have hd := missingGood C hc
    refine ⟨toPath (missing C),pathValid _ hd,?_⟩
    rw [fromTo _ hd]
    ext ⟨x,y,z⟩
    rw [inStack,recovers C hc]

end
end OMA.P_mo_380253_c2

open OMA.S_mo_380253_c2 OMA.P_mo_380253_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_380253_c2.main := by
  intro n
  exact ⟨detTree n,detPaths n,count n⟩
