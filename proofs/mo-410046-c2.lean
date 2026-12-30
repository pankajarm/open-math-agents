import OMAStatements.S_mo_410046_c2

/- Richard Stanley's comment suggests the content factors. We obtain
   them by changing variables in the two alternants after separating
   the mixed product. The leading coefficient counts raising paths. -/

namespace OMA.S_mo_410046_c2
open Finset
noncomputable section

private abbrev idx {m : ℕ} : Shape m := fun i => i.val
private abbrev shift {m : ℕ} (a : Shape m) (k : Shape m) : Shape m := fun i => a i + k i
private abbrev sig {m : ℕ} (s : Equiv.Perm (Fin m)) : ℚ := ((s.sign : ℤ) : ℚ)

private theorem sigSq {m : ℕ} (s : Equiv.Perm (Fin m)) : sig s * sig s = 1 := by
  simp [sig, ← Int.cast_mul]

private theorem idxLe {m : ℕ} {a : Shape m} (ha : StrictMono a) (i : Fin m) :
    i.val ≤ a i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
   induction i using Fin.induction with
   | zero => simp
   | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (ha Fin.castSucc_lt_succ))

private theorem memSh {m d : ℕ} {a : Shape m} :
    a ∈ shapes m d ↔ StrictMono a ∧ size a = d := by
  rw [shapes, mem_filter, mem_finAntidiagonal, and_comm]
  apply and_congr_right
  intro ha
  have h : size a + ∑ i : Fin m, i.val = ∑ i, a i := by
    rw [size, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (idxLe ha i)
  omega

private theorem shapeZero (m : ℕ) : shapes m 0 = {idx} := by
  ext a
  rw [mem_singleton,memSh]
  constructor
  · rintro ⟨h,e⟩
    ext i
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ => Nat.zero_le (a j - j.val))).mp e i (mem_univ i))) (idxLe h i)
  · rintro rfl
    exact ⟨fun _ _ h => h, by simp [size,idx]⟩

private theorem shapeStep {m d : ℕ} {a : Shape m} (ha : a ∈ shapes m d)
    (k : Shape m) (j : ℕ) (hk : ∑ i,k i = j) :
    ∑ i, shift a k i = d+j+∑ i : Fin m,i.val := by
  rw [shapes,mem_filter,mem_finAntidiagonal] at ha
  unfold shift
  rw [sum_add_distrib,hk,ha.1]
  omega

private def mark {m : ℕ} (e a : Shape m) : ℚ :=
  if Function.Injective e ∧ e ∘ Tuple.sort e = a then sig (Tuple.sort e) else 0

private theorem markSelf {m : ℕ} {e : Shape m} (he : StrictMono e) (a : Shape m) :
    mark e a = if e = a then 1 else 0 := by
  simp [mark,he.injective,Tuple.sort_eq_refl_iff_monotone.mpr he.monotone,sig]

private theorem markLe {m : ℕ} {a e b : Shape m} (ha : StrictMono a)
    (h : ∀ i, a i ≤ e i) (hmark : mark e b ≠ 0) : ∀ i, a i ≤ b i := by
  unfold mark at hmark
  split at hmark
  next he =>
    rw [← he.2]
    intro i
    have hi : StrictMono (e ∘ Tuple.sort e) := (Tuple.monotone_sort e).strictMono_of_injective
      (he.1.comp (Tuple.sort e).injective)
    by_contra! hlt
    have hcard : (Iic i).card ≤ (Iio i).card := by
      apply card_le_card_of_injOn (Tuple.sort e) _ (Tuple.sort e).injective.injOn
      intro j hj
      have hj : j ≤ i := mem_Iic.mp hj
      apply mem_Iio.mpr
      exact ha.lt_iff_lt.mp ((h _).trans_lt ((hi.monotone hj).trans_lt hlt))
    simp at hcard
  next => contradiction

private def alt {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R) (a : Shape m) :=
  (Matrix.of fun i j => x i ^ a j).det

private theorem altPerm {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R) (e : Shape m)
    (s : Equiv.Perm (Fin m)) :
    alt x (e ∘ s) = (s.sign : ℤ) * alt x e := by
  exact Matrix.det_permute' s (Matrix.of fun i j => x i ^ e j)

private theorem altSort {R : Type*} [CommRing R] [Algebra ℚ R] {m d : ℕ}
    (x : Fin m → R) (e : Shape m) (h : ∑ i, e i = d + ∑ i : Fin m, i.val) :
    alt x e = ∑ a ∈ shapes m d, algebraMap ℚ R (mark e a) * alt x a := by
  by_cases he : Function.Injective e
  · let s := Tuple.sort e
    have hs : e ∘ s ∈ shapes m d := by
      rw [shapes,mem_filter,mem_finAntidiagonal]
      exact ⟨(Equiv.sum_comp s e).trans h, (Tuple.monotone_sort e).strictMono_of_injective
        (he.comp s.injective)⟩
    rw [sum_eq_single_of_mem _ hs]
    · rw [mark,if_pos ⟨he,rfl⟩,altPerm]
      dsimp only [s]
      have heq : algebraMap ℚ R (sig (Tuple.sort e)) = ((Tuple.sort e).sign : ℤ) := by simp [sig]
      rw [heq, ← mul_assoc, ← Int.cast_mul, show ((Tuple.sort e).sign : ℤ) * ((Tuple.sort e).sign : ℤ) = 1 by rw [← Units.val_mul, Int.units_mul_self]; rfl]
      simp
    · intro b _ hb
      rw [mark, if_neg (fun h => hb h.2.symm),map_zero,zero_mul]
  · have hz : alt x e = 0 := by
      obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp he
      rw [alt, ← Matrix.det_transpose]
      exact Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])
    rw [hz]
    simp [mark,he]

private theorem markPerm {m : ℕ} (e a : Shape m) (s : Equiv.Perm (Fin m)) :
    mark (e ∘ s) a = sig s * mark e a := by
  have h : Function.Injective (e ∘ s) ↔ Function.Injective e :=
    ⟨fun h => by simpa [Function.comp_assoc] using h.comp s.symm.injective, fun h => h.comp s.injective⟩
  simp only [mark,h,Tuple.comp_perm_comp_sort_eq_comp_sort]
  split
  next ht =>
    have hb : (Tuple.sort (e ∘ s)).trans s = Tuple.sort e := by
      apply Tuple.eq_sort_iff.mpr
      refine ⟨Tuple.monotone_sort (e ∘ s), fun i j hij he => ?_⟩
      exact False.elim (hij.ne ((ht.1.comp ((Tuple.sort (e ∘ s)).trans s).injective) he))
    have he : sig (Tuple.sort (e ∘ s)) * sig s = sig (Tuple.sort e) := by
      rw [← hb]
      simp [sig, Equiv.Perm.sign_trans, mul_comm]
    rw [← he, ← mul_assoc, mul_comm (sig s), mul_assoc, sigSq, mul_one]
  next => rw [mul_zero]

private def raiseAt {ι : Type*} [DecidableEq ι] (k : ι → ℕ) (i : ι) :=
  fun j => k j + if j = i then 1 else 0

private theorem raiseSum {ι : Type*} [DecidableEq ι] [Fintype ι] (k : ι → ℕ) (i : ι) :
    ∑ j, raiseAt k i j = (∑ j, k j) + 1 := by simp [raiseAt,sum_add_distrib]

private theorem raisePerm {m : ℕ} (e : Shape m) (s : Equiv.Perm (Fin m)) (i : Fin m) :
    raiseAt (e ∘ s) i = raiseAt e (s i) ∘ s := by
  ext j
  simp [raiseAt]

private theorem raiseSort {m d : ℕ} (e a : Shape m)
    (h : ∑ i, e i = d + ∑ i : Fin m, i.val) :
    ∑ i, mark (raiseAt e i) a = ∑ b ∈ shapes m d, mark e b * ∑ i, mark (raiseAt b i) a := by
  by_cases he : Function.Injective e
  · let s := Tuple.sort e
    have hs : e ∘ s ∈ shapes m d := by
      rw [shapes,mem_filter,mem_finAntidiagonal]
      exact ⟨(Equiv.sum_comp s e).trans h, (Tuple.monotone_sort e).strictMono_of_injective
        (he.comp s.injective)⟩
    rw [sum_eq_single_of_mem _ hs]
    · rw [mark,if_pos ⟨he,rfl⟩]
      simp_rw [raisePerm, markPerm, ← mul_sum]
      rw [Equiv.sum_comp s (fun i => mark (raiseAt e i) a)]
      exact (by dsimp [s]; rw [← mul_assoc, sigSq, one_mul])
    · intro b _ hb
      rw [mark,if_neg (fun h => hb h.2.symm),zero_mul]
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp he
    let s := Equiv.swap i j
    have hs : e ∘ s = e := by
      ext l
      by_cases h1 : l = i
      · simp [s,h1,hij]
      by_cases h2 : l = j
      · simp [s,h2,hij]
      simp [s,Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hh : (∑ l, mark (raiseAt e l) a) = -(∑ l, mark (raiseAt e l) a) := by
      calc
        _ = ∑ l, mark (raiseAt (e ∘ s) l) a := by rw [hs]
        _ = sig s * ∑ l, mark (raiseAt e l) a := by
          simp_rw [raisePerm,markPerm,← mul_sum]
          rw [Equiv.sum_comp s (fun l => mark (raiseAt e l) a)]
        _ = _ := by simp [sig,s,hne]
    rw [sum_eq_zero (fun b _ => show mark e b * _ = 0 by simp [mark,he])]
    linear_combination hh / 2

private theorem riseNonneg {m : ℕ} {e : Shape m} (he : StrictMono e) (i : Fin m)
    (a : Shape m) : 0 ≤ mark (raiseAt e i) a := by
  have h : Monotone (raiseAt e i) := by
    intro j k hj
    rcases hj.eq_or_lt with rfl|hj
    · exact le_refl _
    · have := he hj
      unfold raiseAt
      split <;> split <;> omega
  simp [mark,Tuple.sort_eq_refl_iff_monotone.mpr h,sig]
  split <;> norm_num

private theorem predShape {m d : ℕ} {a : Shape m} (ha : a ∈ shapes m (d+1)) :
    ∃ b ∈ shapes m d, ∃ i, raiseAt b i = a := by
  obtain ⟨hs,hsize⟩ := memSh.mp ha
  have hn : ∃ i, i.val < a i := by
    by_contra! h
    have hz : size a = 0 := sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (h i)
    omega
  let i := (univ.filter (fun i => i.val < a i)).min' (by obtain ⟨i,hi⟩ := hn; exact ⟨i,by simp [hi]⟩)
  have hi : i.val < a i := (mem_filter.mp (min'_mem (univ.filter (fun i => i.val < a i)) _)).2
  have hmin : ∀ j < i, a j = j.val := by
    intro j hj
    apply le_antisymm _ (idxLe hs j)
    by_contra! h
    exact (not_le_of_gt hj) (min'_le _ j (by simp [h]))
  let b := fun j => a j - if j = i then 1 else 0
  have he : raiseAt b i = a := by
    ext j
    by_cases h : j = i
    · subst j
      simp [raiseAt,b, Nat.sub_add_cancel (show 1 ≤ a i by omega)]
    · simp [raiseAt,b,h]
  have hb : StrictMono b := by
    intro j k hj
    have h := hs hj
    by_cases hk : k = i
    · subst k
      have hlt : j.val < i.val := hj
      simp only [b,hj.ne,if_false,if_true,hmin j hj]
      omega
    · simp only [b,hk,if_false]
      omega
  refine ⟨b, ?_,i,he⟩
  rw [shapes,mem_filter,mem_finAntidiagonal] at ha ⊢
  have hm := raiseSum b i
  rw [he] at hm
  exact ⟨by omega,hb⟩

private abbrev layer (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  piAntidiag (univ : Finset ι) d

private theorem memLayer {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {k : ι → ℕ} :
    k ∈ layer ι d ↔ ∑ i, k i = d := by simp [layer]

private def weight {ι : Type*} [Fintype ι] (k : ι → ℕ) : ℚ :=
  ∏ i, 1 / (k i).factorial

private theorem layerStep {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (g : (ι → ℕ) → ℚ) :
    (d+1 : ℚ) * ∑ k ∈ layer ι (d+1), weight k * g k =
      ∑ k ∈ layer ι d, weight k * ∑ i, g (raiseAt k i) := by
  rw [mul_sum]
  have h : ∀ k ∈ layer ι (d+1), (d+1 : ℚ) * (weight k * g k) =
      ∑ i, ((k i : ℚ)*weight k) * g k := by
    intro k hk
    rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, memLayer.mp hk,Nat.cast_add,Nat.cast_one,mul_assoc]
  rw [sum_congr rfl h, sum_comm]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter_of_ne (p := fun k => k i ≠ 0) (by
    intro k _ h hk
    simp [hk] at h)]
  refine sum_bij' (fun k _ => fun j => k j - if j = i then 1 else 0)
    (fun k _ => raiseAt k i) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hm,hn⟩ := mem_filter.mp hk
    rw [memLayer] at hm ⊢
    have hh : raiseAt (fun j => k j - if j = i then 1 else 0) i = k := by
      ext j
      by_cases h : j = i
      · subst j
        simp [raiseAt, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
      · simp [raiseAt,h]
    have hs := raiseSum (fun j => k j - if j = i then 1 else 0) i
    rw [hh,hm] at hs
    omega
  · intro k hk
    simp [mem_filter,raiseSum,memLayer.mp hk,raiseAt]
  · intro k hk
    ext j
    by_cases h : j = i
    · subst j
      simp [raiseAt,Nat.sub_add_cancel (Nat.pos_of_ne_zero (mem_filter.mp hk).2)]
    · simp [raiseAt,h]
  · intro k _
    ext j
    simp [raiseAt]
  · intro k hk
    have h0 : 0 < k i := Nat.pos_of_ne_zero (mem_filter.mp hk).2
    have he : raiseAt (fun j => k j - if j = i then 1 else 0) i = k := by
      ext j
      by_cases h : j = i
      · subst j
        simp [raiseAt,Nat.sub_add_cancel h0]
      · simp [raiseAt,h]
    rw [he]
    congr 1
    unfold weight
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => 1 / ((k j - if j = i then 1 else 0).factorial : ℚ)) (mem_univ i)]
    have hc : (∏ j ∈ univ.erase i, 1 / ((k j - if j = i then 1 else 0).factorial : ℚ)) =
        ∏ j ∈ univ.erase i, 1 / ((k j).factorial : ℚ) :=
      prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
    rw [hc,← mul_assoc]
    congr 1
    simp only [if_true]
    have hf : (k i).factorial = k i * (k i-1).factorial := by
      simpa [Nat.sub_add_cancel h0] using Nat.factorial_succ (k i-1)
    rw [hf,Nat.cast_mul]
    have : (k i : ℚ) ≠ 0 := by positivity
    field_simp

private abbrev Grid (m n : ℕ) := (Fin m × Fin n) → ℕ
private def row {m n : ℕ} (k : Grid m n) : Shape m := fun i => ∑ j, k (i,j)
private def col {m n : ℕ} (k : Grid m n) : Shape n := fun j => ∑ i, k (i,j)

private theorem rowSum {m n d : ℕ} {k : Grid m n} (hk : k ∈ layer (Fin m × Fin n) d) :
    ∑ i, row k i = d := by
  rw [← memLayer.mp hk,Fintype.sum_prod_type]
  rfl

private theorem colSum {m n d : ℕ} {k : Grid m n} (hk : k ∈ layer (Fin m × Fin n) d) :
    ∑ i, col k i = d := by
  unfold col
  rw [sum_comm]
  exact rowSum hk

private theorem rowRaise {m n : ℕ} (k : Grid m n) (i : Fin m) (j : Fin n) :
    shift idx (row (raiseAt k (i,j))) = raiseAt (shift idx (row k)) i := by
  ext l
  simp [row,raiseAt,shift,sum_add_distrib,Prod.mk.injEq,ite_and,add_assoc]

private theorem colRaise {m n : ℕ} (k : Grid m n) (i : Fin m) (j : Fin n) :
    shift idx (col (raiseAt k (i,j))) = raiseAt (shift idx (col k)) j := by
  ext l
  simp [col,raiseAt,shift,sum_add_distrib,Prod.mk.injEq,ite_and,add_assoc]

private def lead {m n : ℕ} (d : ℕ) (f : Shape m) (g : Shape n) : ℚ :=
  ∑ k ∈ layer (Fin m × Fin n) d, weight k *
    (mark (shift idx (row k)) f * mark (shift idx (col k)) g)

private def rise {m : ℕ} (e a : Shape m) := ∑ i, mark (raiseAt e i) a

private theorem leadStep {m n : ℕ} (d : ℕ) (f : Shape m) (g : Shape n) :
    (d+1 : ℚ) * lead (d+1) f g =
      ∑ a ∈ shapes m d, ∑ b ∈ shapes n d, lead d a b * (rise a f * rise b g) := by
  unfold lead rise
  rw [layerStep]
  simp_rw [sum_mul]
  rw [sum_comm]
  conv_rhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hr : ∑ i, shift idx (row k) i = d + ∑ i : Fin m, i.val := by
    unfold shift
    rw [sum_add_distrib,rowSum hk,add_comm]
  have hc : ∑ i, shift idx (col k) i = d + ∑ i : Fin n, i.val := by
    unfold shift
    rw [sum_add_distrib,colSum hk,add_comm]
  rw [Fintype.sum_prod_type]
  simp_rw [rowRaise,colRaise,← mul_sum,← sum_mul,raiseSort _ f hr, raiseSort _ g hc]
  conv_lhs => rw [sum_mul]
  rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun b _ => by ring

private theorem risePos {m : ℕ} {a b : Shape m} (ha : StrictMono a) (hb : StrictMono b)
    (i : Fin m) (he : raiseAt a i = b) : 0 < rise a b := by
  exact sum_pos' (fun j _ => riseNonneg ha j b) ⟨i, mem_univ i, by rw [he,markSelf hb]; simp⟩

private theorem leadPos {m n d : ℕ} {f : Shape m} {g : Shape n}
    (hf : f ∈ shapes m d) (hg : g ∈ shapes n d) : 0 < lead d f g := by
  induction d generalizing f g with
  | zero =>
    rw [shapeZero,mem_singleton] at hf hg
    subst f g
    have h : StrictMono (idx (m := m)) := fun _ _ h => h
    have h' : StrictMono (idx (m := n)) := fun _ _ h => h
    have h1 : shift idx (row (0 : Grid m n)) = idx := by ext; simp [shift,row]
    have h2 : shift idx (col (0 : Grid m n)) = idx := by ext; simp [shift,col]
    simp [lead,layer,weight,h1,h2,markSelf h,markSelf h']
  | succ d ih =>
    obtain ⟨a,ha,i,he⟩ := predShape hf
    obtain ⟨b,hb,j,hj⟩ := predShape hg
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (d+1 : ℚ))
    rw [leadStep]
    have hn : ∀ c ∈ shapes m d, ∀ e ∈ shapes n d, 0 ≤ lead d c e * (rise c f * rise e g) :=
      fun c hc e he => mul_nonneg (ih hc he).le (mul_nonneg
        (sum_nonneg fun l _ => riseNonneg (memSh.mp hc).1 l f)
        (sum_nonneg fun l _ => riseNonneg (memSh.mp he).1 l g))
    exact sum_pos' (fun c hc => sum_nonneg (hn c hc)) ⟨a,ha,
      sum_pos' (hn a ha) ⟨b,hb,mul_pos (ih ha hb) (mul_pos
        (risePos (memSh.mp ha).1 (memSh.mp hf).1 i he)
        (risePos (memSh.mp hb).1 (memSh.mp hg).1 j hj))⟩⟩

private def term {ι : Type*} [Fintype ι] (k : ι → ℕ) : Polynomial ℚ :=
  ∏ i, Polynomial.C (1 / (k i).factorial : ℚ) * ascPochhammer ℚ (k i)

private def mix {m n : ℕ} (d : ℕ) (f : Shape m) (g : Shape n) : Polynomial ℚ :=
  ∑ k ∈ layer (Fin m × Fin n) d,
    Polynomial.C (mark (shift idx (row k)) f * mark (shift idx (col k)) g) * term k

private theorem termDegree {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    (term k).natDegree = ∑ i, k i ∧ (term k).leadingCoeff = weight k := by
  have h : ∀ i, Polynomial.C (1 / (k i).factorial : ℚ) * ascPochhammer ℚ (k i) ≠ 0 := by
    intro i
    apply mul_ne_zero (by simp; positivity) (monic_ascPochhammer _ _).ne_zero
  constructor
  · unfold term
    rw [Polynomial.natDegree_prod _ _ (fun i _ => h i)]
    apply sum_congr rfl
    intro i _
    rw [Polynomial.natDegree_C_mul (by positivity)]
    suffices ∀ j, (ascPochhammer ℚ j).natDegree = j from this _
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_right, Polynomial.natDegree_mul (monic_ascPochhammer _ _).ne_zero
        (by rw [← Polynomial.C_eq_natCast]; exact Polynomial.X_add_C_ne_zero _), ih]
      rw [← Polynomial.C_eq_natCast, Polynomial.natDegree_add_C, Polynomial.natDegree_X]
  · unfold term weight
    rw [Polynomial.leadingCoeff_prod]
    exact prod_congr rfl fun i _ => by simp [Polynomial.leadingCoeff_mul, (monic_ascPochhammer _ _).leadingCoeff]

private theorem mixDegree {m n d : ℕ} {f : Shape m} {g : Shape n}
    (hf : f ∈ shapes m d) (hg : g ∈ shapes n d) :
    (mix d f g).natDegree = d ∧ (mix d f g).leadingCoeff = lead d f g := by
  have hc : (mix d f g).coeff d = lead d f g := by
    rw [mix,lead, Polynomial.finsetSum_coeff]
    apply sum_congr rfl
    intro k hk
    rw [Polynomial.coeff_C_mul,← (memLayer.mp hk),← (termDegree k).1,Polynomial.coeff_natDegree,
      (termDegree k).2,mul_comm]
  have hn : (mix d f g).natDegree ≤ d := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    exact (Polynomial.natDegree_C_mul_le _ _).trans_eq ((termDegree k).1.trans (memLayer.mp hk))
  have he := le_antisymm hn (Polynomial.le_natDegree_of_ne_zero (hc.trans_ne (leadPos hf hg).ne'))
  exact ⟨he, by rw [← Polynomial.coeff_natDegree,he,hc]⟩

private def mon {m n : ℕ} (f : Shape m) (g : Shape n) : Polynomial ℚ :=
  Polynomial.C (lead (size f) f g)⁻¹ * mix (size f) f g

private theorem monicMix {m n d : ℕ} {f : Shape m} {g : Shape n}
    (hf : f ∈ shapes m d) (hg : g ∈ shapes n d) :
    (mon f g).Monic ∧ (mon f g).natDegree = d := by
  obtain ⟨hd,hl⟩ := mixDegree hf hg
  rw [mon,(memSh.mp hf).2]
  have hp := (leadPos hf hg).ne'
  exact ⟨by rw [Polynomial.Monic,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,hl,inv_mul_cancel₀ hp],
    by rw [Polynomial.natDegree_C_mul (inv_ne_zero hp),hd]⟩

open PowerSeries
private abbrev PS := PowerSeries ℚ
private def rising (u : ℚ) (k : ℕ) := (ascPochhammer ℚ k).eval u / k.factorial
private def gen (u : ℚ) : PS := PowerSeries.mk (rising u)
private def B (u : ℚ) (t : PS) : PS := (gen u).subst t
private def var (x : ℚ) : PS := C x * X
private def trans (a : PS) := a * (1-a)⁻¹

private theorem riseEq (u : ℚ) (k : ℕ) : rising u k = Ring.multichoose u k := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer u k
  have hh : ∀ p : Polynomial ℕ, p.smeval u = (p.map (Nat.castRingHom ℚ)).eval u := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [ha,hb]
    | monomial n a => simp [Polynomial.smeval_monomial,nsmul_eq_mul]
  rw [nsmul_eq_mul, hh, ascPochhammer_map] at h
  unfold rising
  rw [← h,mul_div_cancel_left₀ _ (by positivity)]

private theorem genAdd (u v : ℚ) : gen (u+v) = gen u * gen v := by
  ext k
  simp only [gen,coeff_mk,riseEq,coeff_mul]
  have h := Ring.add_choose_eq k (Commute.all (-u) (-v))
  rw [← neg_add] at h
  simp only [Ring.choose_neg',Units.smul_def,zsmul_eq_mul,Int.coe_negOnePow,Int.natAbs_natCast] at h
  apply mul_left_cancel₀ (pow_ne_zero k (show (-1 : ℚ) ≠ 0 by norm_num))
  rw [h,mul_sum]
  exact sum_congr rfl fun z hz => by
    rw [← HasAntidiagonal.mem_antidiagonal.mp hz,pow_add]
    ring

private theorem genZero : gen 0 = 1 := by
  ext k
  cases k <;> simp [gen,riseEq,Ring.multichoose_zero_succ]

private theorem genOne : (1-X) * gen 1 = 1 := by
  ext k
  cases k <;> simp [sub_mul,gen,coeff_succ_X_mul,riseEq,Ring.multichoose_one]

private theorem substOK {t : PS} (ht : constantCoeff t = 0) : HasSubst t := by
  simp [HasSubst,← constantCoeff.eq_def,ht]

private theorem Badd (u v : ℚ) (t : PS) (ht : constantCoeff t = 0) :
    B (u+v) t = B u t * B v t := by rw [B,genAdd,subst_mul (substOK ht)]; rfl

private theorem Bzero (t : PS) (ht : constantCoeff t = 0) : B 0 t = 1 := by
  rw [B,genZero,← coe_substAlgHom (substOK ht),map_one]

private theorem Bone (t : PS) (ht : constantCoeff t = 0) : (1-t) * B 1 t = 1 := by
  have h : (substAlgHom (substOK ht) (R := ℚ)) ((1-X)*gen 1) = 1 := by rw [genOne,map_one]
  rw [map_mul,map_sub,map_one,coe_substAlgHom,subst_X (substOK ht)] at h
  exact h

private theorem Bnat (a : ℕ) (u : ℚ) (t : PS) (ht : constantCoeff t = 0) :
    B (a*u) t = B u t ^ a := by
  induction a with
  | zero => simp [Bzero t ht]
  | succ a ih =>
    rw [Nat.cast_succ, add_mul,one_mul,Badd _ _ t ht,ih,pow_succ]

private theorem cB (u : ℚ) (t : PS) (ht : constantCoeff t = 0) :
    constantCoeff (B u t) = 1 := by
  rw [B,← coeff_zero_eq_constantCoeff,coeff_subst' (substOK ht),finsum_eq_single _ 0]
  · simp [gen,rising]
  · intro k hk
    simp [coeff_zero_eq_constantCoeff,ht,zero_pow hk]

private theorem root {f g : PS} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (d : ℕ) (hd : 0 < d) (he : f ^ d = g ^ d) : f = g := by
  have hz : (∑ i ∈ range d, f^i * g^(d-1-i)) ≠ 0 := by
    intro h
    have h1 := congrArg constantCoeff h
    simp [hf,hg,hd.ne'] at h1
  have h := geom_sum₂_mul f g d
  rw [he,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hz)

private theorem Bmul (u : ℚ) (s t : PS) (hs : constantCoeff s = 0)
    (ht : constantCoeff t = 0) :
    B u (s+t-s*t) = B u s * B u t := by
  have hc : constantCoeff (s+t-s*t) = 0 := by simp [hs,ht]
  have h1 : B 1 (s+t-s*t) = B 1 s * B 1 t := by
    apply mul_left_cancel₀ (show 1-(s+t-s*t) ≠ 0 by
      intro h
      have h' := congrArg constantCoeff h
      simp [hc] at h')
    rw [Bone _ hc,show 1-(s+t-s*t) = (1-s)*(1-t) by ring, mul_mul_mul_comm, Bone _ hs, Bone _ ht, one_mul]
  have hi : ∀ i : ℤ, B i (s+t-s*t) = B i s * B i t := by
    intro i
    cases i with
    | ofNat k =>
      change B (k : ℚ) _ = B (k : ℚ) _ * B (k : ℚ) _
      rw [← mul_one (k : ℚ),Bnat _ _ _ hc,Bnat _ _ _ hs,
        Bnat _ _ _ ht,h1,mul_pow]
    | negSucc k =>
      let z := (k+1 : ℕ)
      have hz : B (z : ℚ) (s+t-s*t) = B (z : ℚ) s * B (z : ℚ) t := by
        rw [← mul_one (z : ℚ),Bnat _ _ _ hc,Bnat _ _ _ hs,Bnat _ _ _ ht,h1,mul_pow]
      rw [Int.cast_negSucc]
      apply mul_left_cancel₀ (show B (z : ℚ) (s+t-s*t) ≠ 0 by
        intro h; have h' := congrArg constantCoeff h; simp [cB _ _ hc] at h')
      change B (z : ℚ) _ * B (-(z : ℚ)) _ = B (z : ℚ) _ * (B (-(z : ℚ)) s * B (-(z : ℚ)) t)
      conv_lhs => rw [← Badd _ _ _ hc,add_neg_cancel,Bzero _ hc]
      rw [hz,mul_mul_mul_comm,← Badd _ _ _ hs,← Badd _ _ _ ht,add_neg_cancel,Bzero _ hs,Bzero _ ht,one_mul]
  apply root (cB u _ hc) (by simp [cB u _ hs,cB u _ ht]) u.den u.den_pos
  rw [mul_pow,← Bnat _ _ _ hc,← Bnat _ _ _ hs,← Bnat _ _ _ ht,
    show (u.den : ℚ)*u = (u.num : ℚ) by rw [mul_comm, Rat.mul_den_eq_num]]
  exact hi _

private theorem varB (u x : ℚ) : B u (var x) = power u x := by
  rw [B,var,show C x * X = x • (X : PS) by simp [smul_eq_C_mul], ← rescale_eq_subst]
  ext k
  simp [coeff_rescale,gen,power,rising,mul_comm]

private theorem sep (u x y : ℚ) :
    power u (x+y) = power u x * power u y * B u (trans (var x) * trans (var y)) := by
  rw [← varB,← varB,← varB]
  let a := var x
  let b := var y
  have ha : constantCoeff a = 0 := by simp [a,var]
  have hb : constantCoeff b = 0 := by simp [b,var]
  have h : var (x+y) = a+b := by simp [a,b,var,add_mul]
  have hc : constantCoeff (trans a * trans b) = 0 := by simp [trans,ha,hb]
  rw [h,← Bmul _ _ _ ha hb,← Bmul _ _ _ (by simp [ha,hb]) hc]
  congr 1
  have ha' : (1-a) * (1-a)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [ha])
  have hb' : (1-b) * (1-b)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hb])
  unfold trans
  have hp := congrArg₂ (· * ·) ha' hb'
  linear_combination -a*b * hp

private def cut (N : ℕ) := Ideal.span ({X^(N+1)} : Set PS)
private abbrev Q (N : ℕ) := PS ⧸ cut N
private abbrev q (N : ℕ) := Ideal.Quotient.mk (cut N)
private abbrev scalar (N : ℕ) (s : ℚ) := q N (C s)

private theorem low {N : ℕ} {p r : PS} : q N p = q N r ↔ ∀ j ≤ N, coeff j p = coeff j r := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem,cut,Ideal.mem_span_singleton,X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero,Nat.lt_succ_iff]

private theorem vanish {N d : ℕ} (hd : N < d) {t : PS} (ht : X^d ∣ t) : q N t = 0 := by
  rw [← map_zero (q N),low]
  intro i hi
  rw [X_pow_dvd_iff.mp ht i (hi.trans_lt hd),map_zero]

private theorem expandB (N : ℕ) (u : ℚ) (t : PS) (ht : constantCoeff t = 0) :
    q N (B u t) = ∑ k ∈ range (N+1), scalar N (rising u k) * q N t ^ k := by
  simp_rw [scalar, ← map_pow, ← map_mul, ← map_sum]
  rw [low]
  intro j hj
  rw [B,coeff_subst' (substOK ht),map_sum]
  have h : X ∣ t := by rw [← pow_one X, X_pow_dvd_iff]; simpa [coeff_zero_eq_constantCoeff] using ht
  rw [finsum_eq_sum_of_support_subset (s := range (N+1))]
  · exact sum_congr rfl fun k _ => by simp [gen,coeff_mk,coeff_C_mul,smul_eq_mul]
  · intro k hk
    change k ∈ range (N+1)
    rw [mem_range]
    by_contra! h'
    have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd h k) j (by omega)
    exact hk (by simp [hz])

private theorem layerProd {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (u : ι → ℚ) (t : ι → PS) (ht : ∀ i, constantCoeff (t i) = 0) :
    q N (∏ i, B (u i) (t i)) =
      ∑ d ∈ range (N+1), ∑ k ∈ layer ι d,
        scalar N (∏ i, rising (u i) (k i)) * ∏ i, q N (t i) ^ k i := by
  rw [map_prod]
  simp_rw [expandB N _ _ (ht _)]
  rw [Finset.prod_univ_sum]
  simp_rw [prod_mul_distrib,scalar,← map_prod]
  let f := fun k : ι → ℕ => scalar N (∏ i, rising (u i) (k i)) * ∏ i, q N (t i)^k i
  change ∑ k ∈ Fintype.piFinset (fun _ : ι => range (N+1)), f k = ∑ d ∈ range (N+1), ∑ k ∈ layer ι d, f k
  rw [sum_sigma']
  rw [← sum_filter_of_ne (p := fun k => ∑ i,k i ≤ N) (by
    intro k _ hk
    by_contra! hh
    have hz : X^(∑ i,k i) ∣ ∏ i, t i ^ k i := by
      rw [← Finset.prod_pow_eq_pow_sum]
      have h : ∀ i, X^k i ∣ t i ^ k i := by
        intro i
        apply pow_dvd_pow_of_dvd
        rw [← pow_one X,X_pow_dvd_iff]
        simpa [coeff_zero_eq_constantCoeff] using ht i
      choose r hr using h
      exact ⟨∏ i, r i, by simp_rw [hr,prod_mul_distrib]⟩
    unfold f at hk
    simp_rw [← map_pow,← map_prod] at hk
    rw [vanish hh hz,mul_zero] at hk
    contradiction)]
  refine sum_bij' (fun k _ => ⟨∑ i,k i,k⟩) (fun k _ => k.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2),memLayer.mpr rfl⟩
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_sigma.mp hk
    have h3 := memLayer.mp h2
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_), ?_⟩
    · exact (single_le_sum (f := k.2) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt
        (h3.trans_lt (mem_range.mp h1))
    · exact h3.trans_le (Nat.le_of_lt_succ (mem_range.mp h1))
  · intros; rfl
  · intro k hk
    have h := memLayer.mp (mem_sigma.mp hk).2
    exact Sigma.ext h (by rfl)
  · intros; rfl

private theorem altSum {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ} (x : Fin m → R)
    (a : Shape m) : alt x a =
    ∑ s : Equiv.Perm (Fin m), algebraMap ℚ R (sig s) * ∏ i, x (s i) ^ a i := by
  rw [alt,Matrix.det_apply']
  simp [sig]

private theorem altMap {R T : Type*} [CommRing R] [CommRing T] {m : ℕ} (p : R →+* T)
    (x : Fin m → R) (a : Shape m) : p (alt x a) = alt (fun i => p (x i)) a := by
  simp [alt,Matrix.det_apply',map_sum,map_prod]

private theorem gridPerm {R : Type*} [CommRing R] {m n d : ℕ}
    (x : Fin m → R) (y : Fin n → R) (u : ℚ) (f : ℚ →+* R)
    (s : Equiv.Perm (Fin m)) (t : Equiv.Perm (Fin n)) :
    ∑ k ∈ layer (Fin m × Fin n) d, f ((term k).eval u) *
        ∏ ij, (x ij.1 * y ij.2)^k ij =
    ∑ k ∈ layer (Fin m × Fin n) d, f ((term k).eval u) *
        ((∏ i, x (s i) ^ row k i) * ∏ j, y (t j) ^ col k j) := by
  let e := Equiv.prodCongr s t
  refine sum_bij' (fun k _ => k ∘ e) (fun k _ => k ∘ e.symm) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact memLayer.mpr ((Equiv.sum_comp e k).trans (memLayer.mp hk))
  · intro k hk
    exact memLayer.mpr ((Equiv.sum_comp e.symm k).trans (memLayer.mp hk))
  · intros; ext; simp
  · intros; ext; simp
  · intro k _
    have h : term (k ∘ e) = term k :=
      Equiv.prod_comp e (fun ij => Polynomial.C (1/(k ij).factorial : ℚ) * ascPochhammer ℚ (k ij))
    rw [h]
    congr 1
    rw [← Equiv.prod_comp e (fun ij => (x ij.1 * y ij.2)^k ij)]
    simp only [e, Equiv.prodCongr_apply, mul_pow,prod_mul_distrib,row,col, ← Finset.prod_pow_eq_pow_sum]
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    simp only [Prod.map_apply, Function.comp_apply]
    rw [prod_comm (f := fun i j => y (t j)^k (s i,t j))]

private theorem mixedLayer {R : Type*} [CommRing R] [Algebra ℚ R] {m n : ℕ}
    (x : Fin m → R) (y : Fin n → R) (w : ℚ) (d : ℕ) :
    alt x idx * alt y idx * (∑ k ∈ layer (Fin m × Fin n) d, algebraMap ℚ R ((term k).eval w) *
      ∏ ij, (x ij.1 * y ij.2)^k ij) =
    ∑ f ∈ shapes m d, ∑ g ∈ shapes n d, algebraMap ℚ R ((mix d f g).eval w) * alt x f * alt y g := by
  calc
    _ = ∑ k ∈ layer (Fin m × Fin n) d, algebraMap ℚ R ((term k).eval w) *
        alt x (shift idx (row k)) * alt y (shift idx (col k)) := by
      simp only [altSum, shift, pow_add,prod_mul_distrib]
      simp only [sum_mul,mul_sum]
      conv_lhs => arg 2; ext k; rw [sum_comm]
      conv_lhs => rw [sum_comm]
      conv_lhs => arg 2; ext s; rw [sum_comm]
      conv_rhs => arg 2; ext k; rw [sum_comm]
      conv_rhs => rw [sum_comm]
      conv_rhs => arg 2; ext s; rw [sum_comm]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      rw [← mul_sum,gridPerm x y w (algebraMap ℚ R) s t, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by
      simp only [mix,Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, map_sum,
        sum_mul]
      rw [sum_comm]
      conv_rhs => arg 2; ext f; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [altSort x _ (shapeStep (show idx ∈ shapes m 0 by simp [shapeZero]) _ d (rowSum hk)),
        altSort y _ (shapeStep (show idx ∈ shapes n 0 by simp [shapeZero]) _ d (colSum hk)), zero_add]
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl
      intro f _
      exact sum_congr rfl fun g _ => by rw [map_mul,map_mul]; ring

private theorem pairs {R : Type*} [CommRing R] {m : ℕ} (t : Fin m → R) :
    (∏ i, ∏ j ∈ Ioi i, t i * t j) = ∏ i, t i ^ (m-1) := by
  have h : (∏ i, ∏ j ∈ Ioi i, t j) = ∏ j, ∏ i ∈ Iio j, t j := by
    have h1 : ∀ i : Fin m, Ioi i = univ.filter (fun j => i < j) := by intro i; ext; simp
    have h2 : ∀ i : Fin m, Iio i = univ.filter (fun j => j < i) := by intro i; ext; simp
    simp_rw [h1,h2,prod_filter]
    exact prod_comm
  simp_rw [prod_mul_distrib]
  rw [h,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    rw [prod_const,prod_const,← pow_add]
    congr 1
    simp
    omega

private theorem transDiff (u v : PS) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    ((1-u)*(1-v)) * (trans v - trans u) = v-u := by
  have h1 : (1-u) * (1-u)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hu])
  have h2 : (1-v) * (1-v)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hv])
  unfold trans
  linear_combination (1-u)*v*h2 - (1-v)*u*h1

private theorem transAlt {m : ℕ} (x : Fin m → PS) (hx : ∀ i, constantCoeff (x i) = 0) :
    (∏ i, (1-x i)^(m-1)) * alt (fun i => trans (x i)) idx = alt x idx := by
  change _ * (Matrix.vandermonde _).det = (Matrix.vandermonde _).det
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde,← pairs,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => transDiff _ _ (hx i) (hx j)

private theorem transCol (u : ℚ) (v : PS) (hv : constantCoeff v = 0) (m k : ℕ) :
    (B u v * (1-v)^(m-1)) * trans v ^ k =
      v ^ k * B (u + (k : ℚ) - (m-1 : ℕ)) v := by
  have h : B 1 v = (1-v)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one (by simp [hv])).mpr (by rw [mul_comm,Bone _ hv])
  have h1 : B k v = (1-v)⁻¹ ^ k := by rw [← mul_one (k : ℚ),Bnat _ _ _ hv,h]
  have h2 : B (-((m-1:ℕ):ℚ)) v = (1-v)^(m-1) := by
    apply mul_left_cancel₀ (show B (m-1 : ℕ) v ≠ 0 by
      intro he
      have hh := congrArg constantCoeff he
      simp [cB _ _ hv] at hh)
    rw [← Badd _ _ _ hv,add_neg_cancel,Bzero _ hv,← mul_one ((m-1:ℕ):ℚ),Bnat _ _ _ hv,h,
      ← mul_pow,PowerSeries.inv_mul_cancel _ (by simp [hv]),one_pow]
  rw [sub_eq_add_neg (u + (k : ℚ)),Badd _ _ _ hv,Badd _ _ _ hv,h1,h2,trans,mul_pow]
  ring

private def offset (m k : ℕ) (u : ℚ) := u + (k : ℚ) - (m-1 : ℕ)

private theorem transform {m : ℕ} (x : Fin m → PS) (hx : ∀ i, constantCoeff (x i) = 0)
    (f : Shape m) (u : ℚ) :
    (∏ i, B u (x i)) * (∏ i, (1-x i)^(m-1)) * alt (fun i => trans (x i)) f =
      ∑ s : Equiv.Perm (Fin m), C (sig s) *
        ∏ i, (x (s i)) ^ f i * B (offset m (f i) u) (x (s i)) := by
  rw [altSum, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [mul_left_comm,← Equiv.prod_comp s (fun i => B u (x i)),← Equiv.prod_comp s
    (fun i => (1-x i)^(m-1)),← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => transCol _ _ (hx _) _ _

private def mat {m : ℕ} (a f : Shape m) : ℚ :=
  ∑ k ∈ layer (Fin m) (size a - size f), weight k * mark (shift f k) a

private theorem productRise {m : ℕ} (f k : Shape m) (u : ℚ) :
    (∏ i, rising (offset m (f i) u) (k i)) =
      weight k * content (shift f k) f u := by
  have ha : ∀ t : ℚ, ∀ n, (ascPochhammer ℚ n).eval t = ∏ j ∈ range n, (t+j) := by
    intro t n
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval,ih,prod_range_succ]
  unfold weight content
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [rising,ha,shift,Nat.add_sub_cancel_left,offset,div_eq_mul_inv,one_mul]
  rw [mul_comm]
  by_cases h : m = 0
  · exact Fin.elim0 (h ▸ i)
  · congr 1
    exact prod_congr rfl fun j _ => by rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]; ring

private theorem contentInv {m : ℕ} {a f : Shape m} (hf : StrictMono f) (k : Shape m)
    (u : ℚ) (h : mark (shift f k) a ≠ 0) :
    content (shift f k) f u = content a f u := by
  let T := Polynomial.X (R := ℚ)
  let F := fun (i : ℕ) => ∏ j ∈ range i, (T+1-m+j : Polynomial ℚ)
  let G := fun (e : Shape m) => ∏ i, ∏ j ∈ range (e i - f i), (T + f i + 1 - m + j : Polynomial ℚ)
  have hi : ∀ e : Shape m, (∀ i, f i ≤ e i) → (∏ i, F (e i)) =
      (∏ i, F (f i)) * G e := by
    intro e he
    unfold G
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    unfold F
    conv_lhs => rw [← Nat.add_sub_of_le (he i),prod_range_add]
    congr 1
    exact prod_congr rfl fun j _ => by push_cast; ring
  have hfe : ∀ i, f i ≤ shift f k i := fun i => Nat.le_add_right _ _
  have hfa := markLe hf hfe h
  have he : (∏ i, F (shift f k i)) = ∏ i, F (a i) := by
    unfold mark at h
    split at h
    next he =>
      rw [← he.2]
      exact (Equiv.prod_comp (Tuple.sort (shift f k)) (fun i => F (shift f k i))).symm
    next => contradiction
  rw [hi _ hfe, hi _ hfa] at he
  have hn : (∏ i, F (f i)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    apply prod_ne_zero_iff.mpr
    intro j _
    intro h
    have h' := congrArg (fun p : Polynomial ℚ => p.coeff 1) h
    simp [T,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_one] at h'
  have hx := congrArg (Polynomial.eval u) (mul_left_cancel₀ hn he)
  simpa [G,T,content,Polynomial.eval_prod] using hx

private theorem skewLayer {R : Type*} [CommRing R] [Algebra ℚ R] {m d : ℕ}
    (x : Fin m → R) {f : Shape m} (hf : f ∈ shapes m d) (u : ℚ) (j : ℕ) :
    ∑ k ∈ layer (Fin m) j, algebraMap ℚ R (∏ i, rising (offset m (f i) u) (k i)) *
        alt x (shift f k) =
      ∑ a ∈ shapes m (d+j) with ∀ i, f i ≤ a i,
        algebraMap ℚ R (mat a f * content a f u) * alt x a := by
  have hs := (memSh.mp hf).1
  calc
    _ = ∑ k ∈ layer (Fin m) j, ∑ a ∈ shapes m (d+j),
        algebraMap ℚ R (weight k * mark (shift f k) a * content a f u) * alt x a := by
      apply sum_congr rfl
      intro k hk
      rw [altSort x _ (shapeStep hf k j (memLayer.mp hk)),mul_sum, productRise]
      apply sum_congr rfl
      intro a _
      by_cases h : mark (shift f k) a = 0
      · simp [h]
      · rw [contentInv hs k u h, map_mul,map_mul,map_mul]
        ring
    _ = _ := by
      rw [sum_comm, sum_filter]
      apply sum_congr rfl
      intro a ha
      by_cases h : ∀ i, f i ≤ a i
      · rw [if_pos h, mat,(memSh.mp ha).2,(memSh.mp hf).2,Nat.add_sub_cancel_left,
          sum_mul,map_sum,sum_mul]
      · rw [if_neg h]
        apply sum_eq_zero
        intro k _
        have he : mark (shift f k) a = 0 := by
          by_contra he
          exact h (markLe hs (fun i => Nat.le_add_right _ _) he)
        simp [he]

private def out {m : ℕ} (x : Fin m → PS) (f : Shape m) (u : ℚ) :=
  (∏ i, B u (x i)) * (∏ i, (1-x i)^(m-1)) * alt (fun i => trans (x i)) f

private theorem outExpand {m d : ℕ} (N : ℕ) (x : Fin m → PS) (hx : ∀ i, constantCoeff (x i) = 0)
    {f : Shape m} (hf : f ∈ shapes m d) (u : ℚ) :
    q N (out x f u) = ∑ j ∈ range (N+1), ∑ a ∈ shapes m (d+j) with ∀ i, f i ≤ a i,
      scalar N (mat a f * content a f u) * q N (alt x a) := by
  rw [out,transform x hx,map_sum]
  simp only [map_mul,prod_mul_distrib, map_prod, map_pow]
  have step : ∀ s : Equiv.Perm (Fin m),
      (∏ i, q N (B (offset m (f i) u) (x (s i)))) =
      ∑ j ∈ range (N+1), ∑ k ∈ layer (Fin m) j,
        scalar N (∏ i, rising (offset m (f i) u) (k i)) * ∏ i, q N (x (s i))^k i := by
    intro s
    rw [← map_prod]
    exact layerProd N _ _ (fun _ => hx _)
  simp only [step,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_lhs => rw [sum_comm]
  have hs := skewLayer (fun i => q N (x i)) hf u j
  simp only [altMap]
  change _ = ∑ a ∈ shapes m (d+j) with ∀ i, f i ≤ a i, algebraMap ℚ (Q N) (mat a f * content a f u) * alt (fun i => q N (x i)) a
  rw [← hs]
  apply sum_congr rfl
  intro k _
  rw [altSum,mul_sum]
  apply sum_congr rfl
  intro s _
  simp only [shift,pow_add, prod_mul_distrib]
  change algebraMap ℚ (Q N) (sig s) * (_ * (algebraMap ℚ (Q N) _ * _)) = _
  ring

private theorem ker {m n : ℕ} (x : Fin m → ℚ) (y : Fin n → ℚ) (u v w : ℚ) :
    product x y u v w =
      (∏ i, B (u+n*w) (var (x i))) * (∏ j, B (v+m*w) (var (y j))) *
        ∏ p : Fin m × Fin n, B w (trans (var (x p.1)) * trans (var (y p.2))) := by
  have h : ∀ (r : ℕ) (a : ℚ), B (r*w) (var a) = power w a ^ r :=
    fun r a => by rw [Bnat _ _ _ (by simp [var]),varB]
  unfold product
  simp_rw [sep,prod_mul_distrib,Badd _ _ (var _) (by simp [var]),h,varB,
    Fintype.prod_prod_type,prod_const,card_univ,Fintype.card_fin]
  simp only [prod_mul_distrib,prod_pow]
  ring

private theorem mixExpand {m n : ℕ} (N : ℕ) (x : Fin m → PS) (y : Fin n → PS)
    (hx : ∀ i, constantCoeff (x i) = 0) (hy : ∀ j, constantCoeff (y j) = 0)
    (w : ℚ) :
    q N (alt x idx) * q N (alt y idx) *
      q N (∏ p : Fin m × Fin n, B w (x p.1 * y p.2)) =
    ∑ d ∈ range (N+1), ∑ f ∈ shapes m d, ∑ g ∈ shapes n d,
      scalar N ((mix d f g).eval w) * q N (alt x f) * q N (alt y g) := by
  rw [layerProd N _ _ (fun i => by simp [hx,hy]),mul_sum]
  simp only [map_mul, altMap]
  apply sum_congr rfl
  intro d _
  have he := mixedLayer (fun i => q N (x i)) (fun j => q N (y j)) w d
  have hp : ∀ k : Grid m n, (term k).eval w = ∏ i, rising w (k i) := by
    intro k
    simp only [term,Polynomial.eval_prod,Polynomial.eval_mul,Polynomial.eval_C,rising]
    exact prod_congr rfl fun i _ => by ring
  simp_rw [hp] at he
  exact he

private theorem fullExpand {m n : ℕ} (N : ℕ) (x : Fin m → ℚ) (y : Fin n → ℚ) (u v w : ℚ) :
    q N (alt (fun i => var (x i)) idx * alt (fun j => var (y j)) idx * product x y u v w) =
      ∑ d ∈ range (N+1), ∑ f ∈ shapes m d, ∑ g ∈ shapes n d,
        scalar N ((mix d f g).eval w) *
          q N (out (fun i => var (x i)) f (u+n*w)) * q N (out (fun j => var (y j)) g (v+m*w)) := by
  let a := fun i => var (x i)
  let b := fun j => var (y j)
  have ha : ∀ i, constantCoeff (a i) = 0 := by simp [a,var]
  have hb : ∀ j, constantCoeff (b j) = 0 := by simp [b,var]
  have h := mixExpand N (fun i => trans (a i)) (fun j => trans (b j))
    (by simp [trans,ha]) (by simp [trans,hb]) w
  rw [ker,← transAlt a ha,← transAlt b hb]
  simp only [map_mul]
  let A := q N (∏ i, B (u+n*w) (a i)) * q N (∏ i, (1-a i)^(m-1))
  let D := q N (∏ j, B (v+m*w) (b j)) * q N (∏ j, (1-b j)^(n-1))
  calc
    _ = (A*D) * (q N (alt (fun i => trans (a i)) idx) * q N (alt (fun j => trans (b j)) idx) *
        q N (∏ p : Fin m × Fin n, B w (trans (a p.1) * trans (b p.2)))) := by unfold A D a b; ring
    _ = _ := by
      rw [h]
      simp only [mul_sum,out,map_mul]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro f _
      apply sum_congr rfl
      intro g _
      unfold A D a b
      ring

private theorem varAlt {m : ℕ} (x : Fin m → ℚ) (a : Shape m) :
    alt (fun i => var (x i)) a = C (alt x a) * X^(∑ i, a i) := by
  rw [altSum,altSum,map_sum,sum_mul]
  apply sum_congr rfl
  intro s _
  simp only [var,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,map_mul,map_prod,map_pow]
  have he : algebraMap ℚ PS (sig s) = C (algebraMap ℚ ℚ (sig s)) := by simp
  rw [he,mul_assoc]

private abbrev delta (m : ℕ) := ∑ i : Fin m, i.val

private theorem varShape {m d : ℕ} (x : Fin m → ℚ) {a : Shape m} (ha : a ∈ shapes m d) :
    alt (fun i => var (x i)) a = C (alt x a) * X^(d + delta m) := by
  rw [varAlt,(mem_filter.mp ha).1 |> mem_finAntidiagonal.mp]

private theorem coeffTerm {m n l r : ℕ} (N : ℕ) (x : Fin m → ℚ) (y : Fin n → ℚ)
    {a : Shape m} {b : Shape n} (ha : a ∈ shapes m l) (hb : b ∈ shapes n r) (t : ℚ) :
    coeff (N + delta m + delta n)
      (C t * alt (fun i => var (x i)) a * alt (fun j => var (y j)) b) =
      if l+r = N then t * alt x a * alt y b else 0 := by
  rw [varShape x ha, varShape y hb,show C t * (C (alt x a) * X^(l+delta m)) *
    (C (alt y b) * X^(r+delta n)) = C (t*alt x a*alt y b) * X^(l+r+delta m+delta n) by
      rw [map_mul,map_mul,show l+r+delta m+delta n = (l+delta m)+(r+delta n) by omega,pow_add]; ring,
    coeff_C_mul_X_pow]
  by_cases h : l+r = N
  · simp [h]
  · simp [h,Ne.symm h]

private def parts {m n : ℕ} (u v w : ℚ) (d : ℕ) (f : Shape m) (g : Shape n)
    (a : Shape m) (b : Shape n) : ℚ :=
  (mix d f g).eval w * (mat a f * content a f (u+n*w)) * (mat b g * content b g (v+m*w))

private def total {m n : ℕ} (M : ℕ) (x : Fin m → ℚ) (y : Fin n → ℚ) (u v w : ℚ) :=
  ∑ d ∈ range (M+1), ∑ f ∈ shapes m d, ∑ g ∈ shapes n d,
    ∑ j ∈ range (M+1), ∑ a ∈ shapes m (d+j) with ∀ i, f i ≤ a i,
      ∑ k ∈ range (M+1), ∑ b ∈ shapes n (d+k) with ∀ i, g i ≤ b i,
        C (parts u v w d f g a b) * alt (fun i => var (x i)) a * alt (fun j => var (y j)) b

private theorem totalEq {m n : ℕ} (M : ℕ) (x : Fin m → ℚ) (y : Fin n → ℚ) (u v w : ℚ) :
    q M (alt (fun i => var (x i)) idx * alt (fun j => var (y j)) idx * product x y u v w) =
      q M (total M x y u v w) := by
  rw [fullExpand,total]
  simp only [map_sum,map_mul]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro f hf
  apply sum_congr rfl
  intro g hg
  rw [outExpand M _ (by simp [var]) hf, outExpand M _ (by simp [var]) hg]
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [parts, scalar,map_mul]
  ring

private theorem rearrange (M N : ℕ) (h : N ≤ M) (F : ℕ → ℕ → ℕ → ℚ) :
    (∑ d ∈ range (M+1), ∑ j ∈ range (M+1), ∑ k ∈ range (M+1),
      if d+j+(d+k) = N then F d (d+j) (d+k) else 0) =
    ∑ l ∈ range (N+1), ∑ d ∈ range (min l (N-l)+1), F d l (N-l) := by
  let L := ((range (M+1) ×ˢ range (M+1)) ×ˢ range (M+1)).filter
    fun p => p.1.1+p.1.2+(p.1.1+p.2) = N
  calc
    _ = ∑ p ∈ L, F p.1.1 (p.1.1+p.1.2) (p.1.1+p.2) := by
      simp only [L,sum_filter,sum_product]
    _ = _ := by
      rw [sum_sigma']
      refine sum_bij' (fun p _ => ⟨p.1.1+p.1.2,p.1.1⟩)
        (fun p _ => ((p.2,p.1-p.2),N-p.1-p.2)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨⟨d,j⟩,k⟩ hp
        simp only [L,mem_filter,mem_product,mem_range] at hp
        apply mem_sigma.mpr
        exact ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩
      · rintro ⟨l,d⟩ hp
        simp only [mem_sigma,mem_range] at hp
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
          mem_range.mpr (by dsimp; omega)⟩,mem_range.mpr (by dsimp; omega)⟩, ?_⟩
        change d + (l-d) + (d+(N-l-d)) = N
        omega
      · rintro ⟨⟨d,j⟩,k⟩ hp
        simp only [L,mem_filter,mem_product,mem_range] at hp
        change ((d, d+j-d), N-(d+j)-d) = ((d,j),k)
        rw [Nat.add_sub_cancel_left,show N-(d+j)-d=k by omega]
      · rintro ⟨l,d⟩ hp
        simp only [mem_sigma,mem_range] at hp
        exact Sigma.ext (by dsimp; omega) (by rfl)
      · rintro ⟨⟨d,j⟩,k⟩ hp
        simp only [L,mem_filter,mem_product,mem_range] at hp
        simp only [show N-(d+j) = d+k by omega]

private def inner {m n : ℕ} (x : Fin m → ℚ) (y : Fin n → ℚ) (u v w : ℚ)
    (d l r : ℕ) : ℚ :=
  ∑ f ∈ shapes m d, ∑ g ∈ shapes n d,
    ∑ a ∈ shapes m l with ∀ i, f i ≤ a i,
      ∑ b ∈ shapes n r with ∀ i, g i ≤ b i,
        parts u v w d f g a b * alt x a * alt y b

private theorem totalCoeff {m n : ℕ} (M N : ℕ) (h : N ≤ M) (x : Fin m → ℚ) (y : Fin n → ℚ)
    (u v w : ℚ) :
    coeff (N + delta m + delta n) (total M x y u v w) =
      ∑ l ∈ range (N+1), ∑ d ∈ range (min l (N-l)+1), inner x y u v w d l (N-l) := by
  rw [← rearrange M N h,total]
  simp only [map_sum]
  apply sum_congr rfl
  intro d _
  conv_lhs => arg 2; ext f; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_lhs => arg 2; ext f; arg 2; ext g; rw [sum_comm]
  conv_lhs => arg 2; ext f; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  unfold inner
  by_cases h1 : ¬ d+j+(d+k) = N
  · rw [if_neg h1]
    apply sum_eq_zero
    intro f _
    apply sum_eq_zero
    intro g _
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro b hb
    rw [coeffTerm N x y (mem_filter.mp ha).1 (mem_filter.mp hb).1,if_neg h1]
  · rw [if_pos (not_not.mp h1)]
    apply sum_congr rfl
    intro f _
    apply sum_congr rfl
    intro g _
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    rw [coeffTerm N x y (mem_filter.mp ha).1 (mem_filter.mp hb).1,if_pos (not_not.mp h1)]

private def const {m n : ℕ} (a : Shape m) (b : Shape n) (f : Shape m) (g : Shape n) :=
  ((hooks a : ℚ) * hooks b) * lead (size f) f g * mat a f * mat b g

private theorem hooksPos {m : ℕ} (a : Shape m) : 0 < hooks a := by
  apply prod_pos
  intro i _
  apply prod_pos
  intro j hj
  have := mem_range.mp hj
  omega

private theorem factorEq {m n l r : ℕ} {a : Shape m} {b : Shape n}
    (ha : a ∈ shapes m l) (hb : b ∈ shapes n r) (u v w : ℚ) :
    factor const mon a b u v w / ((hooks a : ℚ) * hooks b) =
      ∑ d ∈ range (min l r+1), ∑ f ∈ shapes m d with ∀ i, f i ≤ a i,
        ∑ g ∈ shapes n d with ∀ i, g i ≤ b i, parts u v w d f g a b := by
  rw [factor,(memSh.mp ha).2,(memSh.mp hb).2]
  simp only [sum_div]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro f hf
  apply sum_congr rfl
  intro g hg
  have hp := (leadPos (mem_filter.mp hf).1 (mem_filter.mp hg).1).ne'
  have h1 : (hooks a : ℚ) ≠ 0 := by exact_mod_cast (hooksPos a).ne'
  have h2 : (hooks b : ℚ) ≠ 0 := by exact_mod_cast (hooksPos b).ne'
  rw [const,mon,(memSh.mp (mem_filter.mp hf).1).2,Polynomial.eval_mul,Polynomial.eval_C,parts]
  field_simp

private theorem innerEq {m n : ℕ} (x : Fin m → ℚ) (y : Fin n → ℚ) (u v w : ℚ)
    (l r : ℕ) :
    ∑ d ∈ range (min l r+1), inner x y u v w d l r =
      ∑ a ∈ shapes m l, ∑ b ∈ shapes n r,
        factor const mon a b u v w / ((hooks a : ℚ) * hooks b) * alt x a * alt y b := by
  calc
    _ = ∑ d ∈ range (min l r+1), ∑ a ∈ shapes m l, ∑ b ∈ shapes n r,
        ∑ f ∈ shapes m d with ∀ i, f i ≤ a i,
          ∑ g ∈ shapes n d with ∀ i, g i ≤ b i, parts u v w d f g a b * alt x a * alt y b := by
      apply sum_congr rfl
      intro d _
      unfold inner
      simp only [sum_filter]
      conv_lhs => arg 2; ext f; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro f _
      by_cases h : ∀ i, f i ≤ a i
      · simp [h]
        rw [sum_comm]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [factorEq ha hb]
      simp only [sum_mul]

private theorem result {m n : ℕ} (x : Fin m → ℚ) (y : Fin n → ℚ)
    (hx : Function.Injective x) (hy : Function.Injective y) (u v w : ℚ) (N : ℕ) :
    coeff N (product x y u v w) =
      ∑ l ∈ range (N+1), ∑ a ∈ shapes m l, ∑ b ∈ shapes n (N-l),
        factor const mon a b u v w / ((hooks a : ℚ) * hooks b) * schur x a * schur y b := by
  let M := N + delta m + delta n
  have h := low.mp (totalEq M x y u v w) M le_rfl
  have h1 : alt x idx ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have h2 : alt y idx ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hy
  change coeff (N+delta m+delta n) _ = coeff (N+delta m+delta n) _ at h
  rw [varAlt,varAlt,show C (alt x idx) * X^delta m * (C (alt y idx) * X^delta n) *
      product x y u v w = C (alt x idx * alt y idx) * (X^(delta m+delta n) * product x y u v w) by
        rw [map_mul,pow_add]; ring,
    coeff_C_mul,totalCoeff M N (by unfold M; omega)] at h
  rw [show N+delta m+delta n = N+(delta m+delta n) by omega,coeff_X_pow_mul] at h
  apply mul_left_cancel₀ (mul_ne_zero h1 h2)
  rw [h,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [innerEq, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  change _ = _ * (_ * (alt x a / alt x idx) * (alt y b / alt y idx))
  field_simp

end
end OMA.S_mo_410046_c2

open OMA.S_mo_410046_c2

theorem OMA.solution : type_of% @OMA.S_mo_410046_c2.main := by
  intro m n
  exact ⟨const,mon,fun _ _ hf _ hg => monicMix hf hg,result⟩
