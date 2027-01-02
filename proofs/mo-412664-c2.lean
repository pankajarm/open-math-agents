import OMAStatements.S_mo_412664_c2
open OMA.S_mo_412664_c2 Finset
open scoped Classical
namespace WordWidth
noncomputable section

variable {n : ℕ}

lemma suffix_rec (x : Word n) (i : Fin n) :
    suffix x i.val = bit x i + suffix x (i.val+1) := by
  unfold suffix
  conv_rhs =>
    lhs
    rw [← sum_ite_eq_of_mem (s := univ) i (fun j => bit x j) (mem_univ _)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp
  · simp only [if_neg h]
    split_ifs <;> omega

lemma sum_suffix (x : Word n) : (∑ i : Fin n, suffix x i.val) = level x := by
  unfold suffix level
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  have h : univ.filter (fun i : Fin n => i.val ≤ j.val) = Iic j := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
  rw [h, Fin.card_Iic]

lemma level_mono {x y : Word n} (h : below x y) : level x ≤ level y := by
  rw [← sum_suffix, ← sum_suffix]
  exact sum_le_sum fun i _ => h _

lemma level_unique {x y : Word n} (h : below x y) (he : level y ≤ level x) : x = y := by
  have eq : ∀ k, suffix x k = suffix y k := by
    intro k
    by_cases u : k < n
    · by_contra ne
      have v : level x < level y := by
        rw [← sum_suffix, ← sum_suffix]
        exact sum_lt_sum (fun i _ => h _) ⟨⟨k,u⟩, mem_univ _, lt_of_le_of_ne (h k) ne⟩
      omega
    · unfold suffix
      refine sum_congr rfl fun j _ => ?_
      simp [show ¬ k ≤ j.val by omega]
  funext i
  have e := eq i.val
  rw [suffix_rec, suffix_rec, eq (i.val+1), Nat.add_right_cancel_iff] at e
  cases hx : x i <;> cases hy : y i <;> simp [bit, hx, hy] at e ⊢

def toggle (i : Fin n) (x : Word n) : Word n := fun j =>
  if j = i ∨ j.val+1 = i.val then !(x j) else x j

def can (b : Bool) (i : Fin n) (x : Word n) : Prop :=
  x i ≠ b ∧ ∀ j : Fin n, j.val+1 = i.val → x j = b

lemma toggle_twice (i : Fin n) (x : Word n) : toggle i (toggle i x) = x := by
  funext j
  simp only [toggle]
  split <;> simp

lemma toggles (i j : Fin n) (x : Word n) :
    toggle i (toggle j x) = toggle j (toggle i x) := by
  funext k
  simp only [toggle]
  split_ifs <;> rfl

lemma opposite {b : Bool} {x : Word n} {i : Fin n} (h : can b i x) :
    can (!b) i (toggle i x) := by
  constructor
  · simpa [toggle] using h.1
  · intro j e
    simp [toggle, e, h.2 j e]

lemma reverse_step (b : Bool) (x : Word n) (i : Fin n) :
    can (!b) i (toggle i x) ↔ can b i x :=
  ⟨fun h => by simpa [toggle_twice] using opposite h, opposite⟩

lemma suffix_toggle {x : Word n} {i : Fin n} (h : can true i x) (k : ℕ) :
    suffix (toggle i x) k = suffix x k + if k = i.val then 1 else 0 := by
  have w : x i = false := by simpa using h.1
  have z : ∀ j : Fin n, (if k ≤ j.val then bit (toggle i x) j else 0) +
      (if j.val+1 = i.val ∧ k ≤ j.val then 1 else 0) =
      (if k ≤ j.val then bit x j else 0) + (if i = j ∧ k ≤ i.val then 1 else 0) := by
    intro j
    by_cases a : i = j
    · subst j
      simp [bit,toggle,w]
    by_cases e : j.val + 1 = i.val
    · simp [bit, toggle, e, h.2 j e, a]
    · simp [bit, toggle, e, a, Ne.symm a]
  have s := sum_congr (s₁ := univ) rfl (fun j _ => z j)
  rw [sum_add_distrib,sum_add_distrib] at s
  have hi : (∑ j : Fin n, if i = j ∧ k ≤ i.val then 1 else 0) =
      if k ≤ i.val then 1 else 0 := by simp [ite_and]
  have hj : (∑ j : Fin n, if j.val+1 = i.val ∧ k ≤ j.val then 1 else 0) =
      if k < i.val then 1 else 0 := by
    by_cases e : k < i.val
    · rw [if_pos e]
      let a : Fin n := ⟨i.val-1, by omega⟩
      have d (j : Fin n) : j.val+1 = i.val ∧ k ≤ j.val ↔ j = a := by
        rw [← Fin.val_inj]
        change _ ↔ j.val = i.val - 1
        omega
      simp [d]
    · rw [if_neg e]
      exact sum_eq_zero fun j _ => if_neg (by omega)
  rw [hi,hj] at s
  unfold suffix
  split_ifs at s ⊢ <;> omega

lemma raise {x : Word n} {i : Fin n} (h : can true i x) :
    below x (toggle i x) ∧ level (toggle i x) = level x + 1 := by
  constructor
  · intro k
    rw [suffix_toggle h]
    exact Nat.le_add_right _ _
  · rw [← sum_suffix, ← sum_suffix]
    simp_rw [suffix_toggle h]
    rw [sum_add_distrib]
    simp [Fin.val_inj]

lemma lower {x : Word n} {i : Fin n} (h : can false i x) :
    below (toggle i x) x ∧ level x = level (toggle i x) + 1 := by
  simpa [toggle_twice] using raise (opposite h)

lemma unchanged {i j : Fin n} (hne : i ≠ j) (l : i.val+1 ≠ j.val)
    (r : j.val+1 ≠ i.val) (x : Word n) (b : Bool) :
    can b j (toggle i x) ↔ can b j x := by
  have w (k : Fin n) (e : k.val+1 = j.val) : toggle i x k = x k := by
    have e' : ¬(k = i ∨ k.val+1 = i.val) := by omega
    simp only [toggle, if_neg e']
  simp only [can, show toggle i x j = x j by simp [toggle,r,hne.symm]]
  exact and_congr_right fun _ => forall_congr' fun k =>
    forall_congr' fun e => by rw [w k e]

lemma reorder {i j : Fin n} (b : Bool) (x : Word n) (hne : i ≠ j)
    (hi : can b i x) (hj : can (!b) j (toggle i x)) :
    can (!b) j x ∧ can b i (toggle j x) := by
  have l : i.val+1 ≠ j.val := by
    intro h
    exact (opposite hi).1 (hj.2 i h)
  have r : j.val+1 ≠ i.val := by
    intro h
    exact hj.1 ((opposite hi).2 j h)
  exact ⟨(unchanged hne l r _ _).mp hj,(unchanged hne.symm r l _ _).mpr hi⟩

lemma swap_steps {i j : Fin n} (b : Bool) (x : Word n) (hne : i ≠ j) :
    (can b i x ∧ can (!b) j (toggle i x)) ↔
    (can (!b) j x ∧ can b i (toggle j x)) := by
  refine ⟨fun h => reorder b x hne h.1 h.2, fun h => ?_⟩
  simpa using reorder (!b) x hne.symm h.1 (by simpa using h.2)

def tailW (n k : ℕ) : ℝ := ∑ j : Fin n, if k ≤ j.val then (j.val:ℝ)+1 else 0

lemma startW (n : ℕ) : tailW n 0 = total n := by
  simp [tailW, total]

lemma endW (n : ℕ) : tailW n n = 0 := by
  refine sum_eq_zero fun j _ => ?_
  exact if_neg (not_le.mpr j.isLt)

lemma splitW (j : Fin n) : tailW n j.val = (j.val:ℝ)+1 + tailW n (j.val+1) := by
  unfold tailW
  conv_rhs =>
    lhs
    rw [← sum_ite_eq_of_mem (s := univ) j (fun k => (k.val:ℝ)+1) (mem_univ _)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : j = k
  · subst k
    simp
  · simp only [if_neg h,zero_add]
    split_ifs <;> first | rfl | omega

def coeff (i : Fin n) : ℝ := if i.val = 0 then total n else 2 * tailW n i.val

def w (i : Fin n) := Real.sqrt (coeff i)

lemma sqW (i : Fin n) : w i * w i = coeff i := by
  have ht : 0 ≤ tailW n i.val := by
    apply sum_nonneg
    intro j _
    split <;> positivity
  rw [← sq,w,Real.sq_sqrt]
  unfold coeff
  split <;> positivity

def signed (i : Fin n) (x : Word n) : ℝ :=
  (if can true i x then coeff i else 0) - (if can false i x then coeff i else 0)

lemma sign_step (i : Fin n) (x : Word n) :
    signed i x = (if i.val = 0 then (total n:ℝ) else 0) +
    (∑ j : Fin n, if j.val+1 = i.val then 2 * tailW n (j.val+1) * bit x j else 0)
      - 2 * tailW n i.val * bit x i := by
  by_cases e : i.val = 0
  · cases b : x i <;> simp [signed,can,coeff,e,bit,b,startW]
    ring
  · let p : Fin n := ⟨i.val-1,by omega⟩
    have hp : p.val+1 = i.val := by change i.val-1+1 = _; omega
    have back (j : Fin n) : j.val+1 = i.val ↔ j = p := by omega
    have pred (b : Bool) : (∀ j : Fin n, j.val+1 = i.val → x j = b) ↔ x p = b := by
      simp only [back, forall_eq]
    have z : (∑ j : Fin n, if j.val+1 = i.val then 2 * tailW n (j.val+1) * bit x j else 0)
        = 2 * tailW n i.val * bit x p := by
      simp only [back, sum_ite_eq',mem_univ,if_true,hp]
    rw [z]
    cases a : x i <;> cases b : x p <;> simp [signed,can,pred,coeff,e,bit,a,b]

lemma sign_total (n : ℕ) :
    (∑ i : Fin n, if i.val = 0 then (total n:ℝ) else 0) = total n := by
  cases n with
  | zero => simp [total]
  | succ n =>
    have t (i : Fin (n+1)) : i.val = 0 ↔ i = 0 := by simp
    simp [t]

lemma sign_reindex (j : Fin n) (x : Word n) :
    (∑ i : Fin n, if j.val+1 = i.val then 2 * tailW n (j.val+1) * bit x j else 0)
      = 2 * tailW n (j.val+1) * bit x j := by
  by_cases e : j.val+1 < n
  · let i : Fin n := ⟨j.val+1,e⟩
    have h (k : Fin n) : j.val+1 = k.val ↔ i = k := by
      rw [← Fin.val_inj]
    simp [h]
  · rw [show j.val+1 = n by omega, endW]
    simp

lemma sign_sum (x : Word n) : ∑ i, signed i x = (total n:ℝ) - 2 * level x := by
  simp_rw [sign_step]
  rw [sum_sub_distrib, sum_add_distrib, sign_total, sum_comm]
  simp_rw [sign_reindex]
  rw [add_sub_assoc, ← sum_sub_distrib]
  unfold level
  push_cast
  rw [mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [splitW j]
  ring

abbrev Vec (n : ℕ) := Word n → ℝ

def T (b : Bool) (f : Vec n) (x : Word n) : ℝ :=
  ∑ i : Fin n, if can b i x then w i * f (toggle i x) else 0

def cross (b : Bool) (f : Vec n) (x : Word n) (i j : Fin n) : ℝ :=
  if can b i x ∧ can (!b) j (toggle i x)
  then w i * w j * f (toggle j (toggle i x)) else 0

lemma expand (b : Bool) (f : Vec n) (x : Word n) :
    T b (T (!b) f) x = ∑ i, ∑ j, cross b f x i j := by
  refine sum_congr rfl fun i _ => ?_
  by_cases e : can b i x
  · rw [if_pos e, T, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp [cross, e, mul_ite, mul_assoc]
  · simp [cross, e]

lemma diagonal (f : Vec n) (x : Word n) (i j : Fin n) :
    cross true f x i j - cross false f x j i =
      if i = j then signed i x * f x else 0 := by
  by_cases e : i = j
  · subst j
    have a := reverse_step true x i
    have b := reverse_step false x i
    simp only [cross, if_true, a,b, and_self, toggle_twice,sqW,signed, sub_mul, ite_mul,zero_mul]
  · have h := swap_steps true x e
    simp only [Bool.not_true] at h
    simp only [if_neg e, sub_eq_zero,cross,Bool.not_true,Bool.not_false,h,
      toggles i j x, mul_comm (w i) (w j)]

lemma commutator (f : Vec n) (x : Word n) :
    T true (T false f) x - T false (T true f) x =
      ((total n:ℝ) - 2 * level x) * f x := by
  have a := expand true f x
  have b := expand false f x
  simp only [Bool.not_true, Bool.not_false] at a b
  rw [a,b,sum_comm (f:=cross false f x), ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, diagonal]
  simp [← sum_mul,sign_sum]

def dot (f g : Vec n) := ∑ x, f x * g x

def move (i : Fin n) : Word n ≃ Word n :=
  ⟨toggle i, toggle i, toggle_twice i, toggle_twice i⟩

lemma adjoint (b : Bool) (f g : Vec n) : dot f (T b g) = dot (T (!b) f) g := by
  unfold dot T
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm,sum_comm (s := (univ : Finset (Word n)))]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (move i) (fun x => (if can (!b) i x then w i * f (toggle i x) else 0) * g x)]
  refine sum_congr rfl fun x _ => ?_
  simp only [move,Equiv.coe_fn_mk,toggle_twice,reverse_step]
  split <;> ring

lemma dot_nonneg (f : Vec n) : 0 ≤ dot f f :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma dot_pos {f : Vec n} (h : f ≠ 0) : 0 < dot f f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨x,mem_univ _,mul_self_pos.mpr hx⟩

lemma energy {r : ℕ} (f : Vec n) (h : ∀ x, f x ≠ 0 → level x = r) :
    dot (T false f) (T false f) - dot (T true f) (T true f) =
    ((total n:ℝ) - 2 * r) * dot f f := by
  have a := adjoint true f (T false f)
  have b := adjoint false f (T true f)
  simp only [Bool.not_true,Bool.not_false] at a b
  rw [← a, ← b]
  unfold dot
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sub, commutator]
  by_cases e : f x = 0
  · simp [e]
  rw [h x e]
  ring

def light (b : Bool) (n r : ℕ) := if b then 2*r < total n else total n < 2*r

lemma kernel {r : ℕ} {b : Bool} {f : Vec n}
    (h : ∀ x, f x ≠ 0 → level x = r) (hr : light b n r) (hz : T (!b) f = 0) : f = 0 := by
  by_contra bad
  have he := energy f h
  have e : dot (0 : Vec n) 0 = 0 := by simp [dot]
  cases b with
  | false =>
    have h1 : (total n:ℝ) < 2*r := by exact_mod_cast (show total n < 2*r from hr)
    simp only [Bool.not_false] at hz
    rw [hz,e] at he
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr h1) (dot_pos bad),dot_nonneg (T false f)]
  | true =>
    have h1 : 2*(r:ℝ) < total n := by exact_mod_cast (show 2*r < total n from hr)
    simp only [Bool.not_true] at hz
    rw [hz,e] at he
    linarith [mul_pos (sub_pos.mpr h1) (dot_pos bad), dot_nonneg (T true f)]

def extend (A : Finset (Word n)) (u : A → ℝ) (x : Word n) : ℝ :=
  if h : x ∈ A then u ⟨x,h⟩ else 0

def neighbors (b : Bool) (A : Finset (Word n)) : Finset (Word n) :=
  univ.filter fun y => ∃ x ∈ A, ∃ i, can b i x ∧ toggle i x = y

def restricted (b : Bool) (A : Finset (Word n)) : (A → ℝ) →ₗ[ℝ] (neighbors b A → ℝ) where
  toFun u y := T (!b) (extend A u) y
  map_add' u v := by
    funext y
    simp only [T, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold extend
    split_ifs <;> simp [mul_add]
  map_smul' c u := by
    funext y
    simp only [T,Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold extend
    split_ifs <;> simp [mul_left_comm]

lemma full_zero {b : Bool} {A : Finset (Word n)} {u : A → ℝ}
    (h : restricted b A u = 0) : T (!b) (extend A u) = 0 := by
  funext x
  by_cases e : x ∈ neighbors b A
  · exact congrFun h ⟨x,e⟩
  refine sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · have off : toggle i x ∉ A := by
      intro a
      apply e
      refine mem_filter.mpr ⟨mem_univ _,toggle i x,a,i,?_,toggle_twice i x⟩
      simpa using opposite hi
    simp [extend,off]
  · rfl

lemma expansion {b : Bool} {A : Finset (Word n)} {r : ℕ}
    (hA : ∀ x ∈ A, level x = r) (hr : light b n r) :
    A.card ≤ (neighbors b A).card := by
  have inj : Function.Injective (restricted b A) := by
    intro u v huv
    have he : restricted b A (u-v) = 0 := by rw [map_sub,huv, sub_self]
    have he' : extend A (u-v) = 0 := by
      apply kernel _ hr (full_zero he)
      intro x e
      by_cases h : x ∈ A
      · exact hA x h
      · simp [extend,h] at e
    apply sub_eq_zero.mp
    funext x
    simpa [extend,x.property] using congrFun he' x.val
  have le := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi, Fintype.card_coe] using le

def dir (b : Bool) (x y : Word n) := if b then below x y else below y x

def grade (b : Bool) (x : Word n) : ℕ := if b then level x else total n - level x

def target (b : Bool) (n : ℕ) : ℕ := if b then total n / 2 else total n - total n/2

lemma level_bound (x : Word n) : level x ≤ total n := by
  refine sum_le_sum fun i _ => ?_
  unfold bit
  split <;> simp

lemma dir_unique {b : Bool} {x y : Word n} (h : dir b x y)
    (he : grade b y ≤ grade b x) : x = y := by
  cases b with
  | true => exact level_unique h he
  | false =>
    change total n - level y ≤ total n - level x at he
    exact (level_unique (show below y x from h) (by have := level_bound x; omega)).symm

lemma dir_trans {b : Bool} {x y z : Word n} (h : dir b x y) (e : dir b y z) : dir b x z := by
  cases b with
  | true => exact fun k => le_trans (h k) (e k)
  | false => exact fun k => le_trans (e k) (h k)

lemma separate_dir {b : Bool} {A : Finset (Word n)} (ha : separated A)
    {x y : Word n} (hx : x ∈ A) (hy : y ∈ A) (e : dir b x y) : x = y := by
  cases b with
  | true => exact ha x hx y hy e
  | false => exact (ha y hy x hx e).symm

lemma step_dir {b : Bool} {x : Word n} {i : Fin n} (h : can b i x) :
    dir b x (toggle i x) ∧ grade b (toggle i x) = grade b x + 1 := by
  cases b with
  | true => exact raise h
  | false =>
    refine ⟨(lower h).1, ?_⟩
    simp only [grade,Bool.false_eq_true,if_false]
    have := level_bound x
    have := (lower h).2
    omega

lemma grow (A : Finset (Word n)) (b : Bool) (k : ℕ)
    (hg : ∀ x ∈ A, grade b x = k) (hk : k < target b n) :
    A.card ≤ (neighbors b A).card := by
  cases b with
  | true =>
    change k < total n / 2 at hk
    exact expansion hg (show 2*k < total n by omega)
  | false =>
    change k < total n - total n / 2 at hk
    refine expansion (r:=total n - k) ?_ (show total n < 2*(total n-k) by omega)
    intro x hx
    have h : total n - level x = k := hg x hx
    have := level_bound x
    omega

lemma push_layer (A : Finset (Word n)) (b : Bool) (k m : ℕ) (ha : separated A)
    (hA : ∀ x ∈ A, k ≤ grade b x ∧ grade b x ≤ m)
    (hk : k < target b n) (hm : target b n ≤ m) :
    ∃ B : Finset (Word n), separated B ∧ A.card ≤ B.card ∧
      ∀ y ∈ B, k+1 ≤ grade b y ∧ grade b y ≤ m := by
  let L := A.filter fun x => grade b x = k
  let R := A.filter fun x => ¬ grade b x = k
  let N := neighbors b L
  have onL (x) (hx : x ∈ L) : x ∈ A ∧ grade b x = k := mem_filter.mp hx
  have onR (x) (hx : x ∈ R) : x ∈ A ∧ k+1 ≤ grade b x ∧ grade b x ≤ m := by
    obtain ⟨ha',ne⟩ := mem_filter.mp hx
    have := hA x ha'
    exact ⟨ha',by omega,by omega⟩
  have onN (y) (hy : y ∈ N) : grade b y = k+1 ∧ ∃ x ∈ L, dir b x y := by
    obtain ⟨_,x,hx,i,hc,rfl⟩ := mem_filter.mp hy
    exact ⟨(step_dir hc).2.trans (by rw [(onL x hx).2]),x,hx,(step_dir hc).1⟩
  have cross_ne {x y} (hx : x ∈ N) (hy : y ∈ R) (e : dir b x y) : False := by
    obtain ⟨_,z,hz,hzx⟩ := onN x hx
    have he := separate_dir ha (onL z hz).1 (onR y hy).1 (dir_trans hzx e)
    subst y
    exact (mem_filter.mp hy).2 (onL z hz).2
  have dis : Disjoint N R := by
    refine disjoint_left.mpr fun x hx hy => cross_ne hx hy ?_
    cases b <;> exact fun _ => le_rfl
  have ok {x y} (hx : x ∈ N ∪ R) (hy : y ∈ N ∪ R) (e : dir b x y) : x = y := by
    rcases mem_union.mp hx with i | i <;> rcases mem_union.mp hy with j | j
    · exact dir_unique e (by rw [(onN y j).1,(onN x i).1])
    · exact (cross_ne i j e).elim
    · exact dir_unique e ((onN y j).1.le.trans (onR x i).2.1)
    · exact separate_dir ha (onR x i).1 (onR y j).1 e
  refine ⟨N ∪ R, ?_, ?_, ?_⟩
  · intro x hx y hy e
    cases b with
    | true => exact ok hx hy e
    | false => exact (ok hy hx e).symm
  · have cmp : L.card ≤ N.card := grow L b k (fun x hx => (onL x hx).2) hk
    have eq : L.card + R.card = A.card :=
      card_filter_add_card_filter_not (s:=A) (fun x => grade b x = k)
    rw [card_union_of_disjoint dis, ← eq]
    exact Nat.add_le_add_right cmp _
  · intro y hy
    rcases mem_union.mp hy with h | h
    · rw [(onN y h).1]
      omega
    · exact (onR y h).2

lemma compress (A : Finset (Word n)) (b : Bool) (m : ℕ) (ha : separated A)
    (hA : ∀ x ∈ A, grade b x ≤ m) (hm : target b n ≤ m) :
    ∃ B : Finset (Word n), separated B ∧ A.card ≤ B.card ∧
      ∀ y ∈ B, target b n ≤ grade b y ∧ grade b y ≤ m := by
  suffices ∀ k ≤ target b n, ∃ B : Finset (Word n), separated B ∧ A.card ≤ B.card ∧
      ∀ y ∈ B, k ≤ grade b y ∧ grade b y ≤ m from this _ le_rfl
  intro k
  induction k with
  | zero => intro _; exact ⟨A,ha,le_rfl,fun y hy => ⟨Nat.zero_le _,hA y hy⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨B,hb,ab,w⟩ := ih (by omega)
    obtain ⟨C,hc,bc,u⟩ := push_layer B b k m hb w hk hm
    exact ⟨C,hc,ab.trans bc,u⟩

end
end WordWidth

open WordWidth

theorem OMA.solution : type_of% @OMA.S_mo_412664_c2.main := by
  intro n
  constructor
  · intro x hx y hy e
    exact level_unique e (by rw [(mem_filter.mp hy).2,(mem_filter.mp hx).2])
  · intro A ha
    obtain ⟨B,hb,ab,w⟩ := compress A true (total n) ha
      (fun x _ => level_bound x) (show total n / 2 ≤ total n by omega)
    obtain ⟨C,_,bc,u⟩ := compress B false (total n - total n/2) hb (by
      intro x hx
      have h : total n / 2 ≤ level x := (w x hx).1
      change total n - level x ≤ _
      omega) le_rfl
    refine (ab.trans bc).trans (card_le_card ?_)
    intro y hy
    have h : total n - total n/2 ≤ total n - level y ∧
        total n - level y ≤ total n - total n/2 := u y hy
    have := level_bound y
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
