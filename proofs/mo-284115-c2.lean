import OMAStatements.S_mo_284115_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_284115_c2

private def safe (d : ℤ) (A : List Mon) :=
  ∀ x ∈ A, d * |x.w| ≤ x.q

private def base (A : List Mon) := A.filter (fun x => decide (x.q = 0))

private def regular (d : ℤ) (A : List Mon) :=
  safe d A ∧ base A = [unitTerm]

private lemma unitSafe (d : ℤ) : d * |unitTerm.w| ≤ unitTerm.q := by
  simp [unitTerm]

private lemma mul_safe {d : ℤ} (hd : 0 ≤ d) {A B : List Mon}
    (ha : safe d A) (hb : safe d B) : safe d (mul A B) := by
  intro z hz
  obtain ⟨x,hx,xz⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp xz
  change d * |x.w + y.w| ≤ x.q + y.q
  calc
    _ ≤ d * (|x.w| + |y.w|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hd
    _ = d * |x.w| + d * |y.w| := mul_add _ _ _
    _ ≤ _ := add_le_add (ha x hx) (hb y hy)

private lemma pos_q {d : ℤ} (hd : 0 ≤ d) {A : List Mon}
    (ha : safe d A) (x : Mon) (hx : x ∈ A) : 0 ≤ x.q :=
  le_trans (mul_nonneg hd (abs_nonneg _)) (ha x hx)

private lemma bcons (x : Mon) (A : List Mon) :
    base (x::A) = if x.q = 0 then x :: base A else base A := by
  simp [base,List.filter_cons]

private lemma row {d : ℤ} (hd : 0 ≤ d) {B : List Mon} (hb : safe d B)
    (x : Mon) (hx : 0 ≤ x.q) :
    base (B.map (prod x)) = if x.q = 0 then (base B).map (prod x) else [] := by
  induction B with
  | nil => simp [base]
  | cons y ys ih =>
    have yy := pos_q hd hb y (by simp)
    have rest : safe d ys := fun z hz => hb z (by simp [hz])
    have e : x.q + y.q = 0 ↔ x.q = 0 ∧ y.q = 0 := by omega
    specialize ih rest
    rw [List.map_cons,bcons,bcons,show (prod x y).q = x.q + y.q from rfl,ih]
    by_cases a : x.q = 0 <;> by_cases b : y.q = 0 <;>
      simp [e,a,b]

private lemma base_mul {d : ℤ} (hd : 0 ≤ d) {A B : List Mon}
    (ha : safe d A) (hb : safe d B) : base (mul A B) = mul (base A) (base B) := by
  induction A with
  | nil => simp [base,mul]
  | cons x xs ih =>
    have hx := pos_q hd ha x (by simp)
    specialize ih (fun z hz => ha z (by simp [hz]))
    change base (B.map (prod x) ++ mul xs B) = _
    rw [show ∀ (U V : List Mon), base (U ++ V) = base U ++ base V from
      fun _ _ => List.filter_append _ _, row hd hb x hx, ih]
    by_cases h : x.q = 0 <;> simp [base,h,mul]

private lemma mul_reg {d : ℤ} (hd : 0 ≤ d) {A B : List Mon}
    (ha : regular d A) (hb : regular d B) : regular d (mul A B) := by
  refine ⟨mul_safe hd ha.1 hb.1,?_⟩
  rw [base_mul hd ha.1 hb.1,ha.2,hb.2]
  rfl

private lemma bin_safe (d q w t : ℤ) (h : d*|w| ≤ q) : safe d (bin q w t) := by
  intro x hx
  simp [bin] at hx
  rcases hx with rfl | rfl
  · exact unitSafe d
  · exact h

private lemma bin_reg (d q w t : ℤ) (h : d*|w| ≤ q) (k : 0 < q) :
    regular d (bin q w t) := by
  refine ⟨bin_safe d q w t h,?_⟩
  simp [bin,base,unitTerm,k.ne']

private lemma geom_reg (d q w t : ℤ) (h : d*|w| ≤ q) (k : 0 < q) (K : ℕ) :
    regular d (geom q w t K) := by
  induction K with
  | zero => exact ⟨by simpa [safe,geom] using unitSafe d,rfl⟩
  | succ n ih =>
    have hp : 0 < (n:ℤ)+1 := by positivity
    constructor
    · intro x hx
      rw [geom,List.mem_cons] at hx
      rcases hx with rfl | hx
      · change d * |((n:ℤ)+1)*w| ≤ ((n:ℤ)+1)*q
        rw [abs_mul,abs_of_pos hp,mul_left_comm]
        exact mul_le_mul_of_nonneg_left h hp.le
      · exact ih.1 x hx
    · have hs := ih.2
      unfold base at *
      simp [geom,(mul_pos hp k).ne',hs]

private lemma num_reg (d j : ℤ) (hd : 0 ≤ d) (hj : 0 < j) : regular d (num d j) := by
  unfold num
  exact mul_reg hd (bin_reg _ _ _ _ (by simpa using hj.le) hj)
    (mul_reg hd (bin_reg _ _ _ _ (by simpa using hj.le) (by omega))
      (bin_reg _ _ _ _ (by simpa using hj.le) (by omega)))

private lemma den_reg (d j : ℤ) (hd : 0 ≤ d) (hj : 0 < j) (k : ℕ) :
    regular d (den d j k) := by
  unfold den
  exact mul_reg hd (geom_reg _ _ _ _ (by simpa using hj.le) hj k)
    (mul_reg hd (geom_reg _ _ _ _ (by simpa using hj.le) (by omega) k)
      (geom_reg _ _ _ _ (by simpa using hj.le) (by omega) k))

private lemma core_safe (d : ℤ) (hd : 0 ≤ d) : safe d (core d) := by
  unfold core num
  apply mul_safe hd
  · apply mul_safe hd <;> apply bin_safe <;> simp
  · apply mul_safe hd
    · apply bin_safe
      simp
    · apply mul_safe hd <;> apply bin_safe <;> simp

private lemma rest_reg (d : ℤ) (hd : 0 ≤ d) (K N : ℕ) : regular d (rest d K N) := by
  induction N with
  | zero => exact den_reg _ _ hd (by omega) K
  | succ n ih =>
    rw [rest]
    exact mul_reg hd (num_reg _ _ hd (by omega)) (mul_reg hd (den_reg _ _ hd (by omega) _) ih)

private lemma coeff_cons (q w t : ℤ) (x : Mon) (xs : List Mon) :
    coeff q w t (x::xs) = (if x.q = q ∧ x.w = w ∧ x.t = t then x.a else 0) +
      coeff q w t xs := by simp [coeff]

private lemma support {d : ℤ} {A : List Mon} (h : safe d A)
    (q w t : ℤ) (k : q < d * |w|) : coeff q w t A = 0 := by
  induction A with
  | nil => simp [coeff]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have e : ¬ (x.q = q ∧ x.w = w ∧ x.t = t) := by
      rintro ⟨rfl,rfl,_⟩
      exact k.not_ge h1
    rw [coeff_cons,if_neg e,ih (fun z hz => h z (by simp [hz])),zero_add]

private lemma sector_order (p m : ℤ) (hp : 3 ≤ p) (N K : ℕ) (q t : ℤ)
    (hq : q < p*m^2 - 2*|m|) : sector p m N K q t = 0 := by
  have hd := abs_nonneg m
  unfold sector raw
  apply support (mul_safe hd (core_safe _ hd) (rest_reg _ hd K N).1)
  rw [abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ p by omega)]
  calc
    _ < p*m^2 := by omega
    _ = p*|m|^2 := by rw [sq_abs]
    _ = _ := by ring

private lemma coeff_zero (A : List Mon) (t : ℤ) :
    coeff 0 0 t A = coeff 0 0 t (base A) := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    rw [bcons]
    by_cases h : x.q = 0
    · rw [if_pos h,coeff_cons,coeff_cons,ih]
    · rw [if_neg h,coeff_cons,ih]
      simp [h]

private lemma right_unit_list (A : List Mon) : mul A [unitTerm] = A := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    change prod x unitTerm :: mul xs [unitTerm] = _
    rw [ih]
    simp [prod,unitTerm]

private lemma core_coeff (t : ℤ) :
    coeff 0 0 t (core 0) = (if t = 0 then 2 else 0) - (if t = -3 then 2 else 0) := by
  simp [coeff,core,num,bin,mul,unitTerm,prod,show (0:ℤ) = t ↔ t = 0 from eq_comm,show (-3:ℤ) = t ↔ t = -3 from eq_comm]
  split_ifs <;> norm_num

private lemma neutral (p : ℤ) (N K : ℕ) (t : ℤ) :
    sector p 0 N K 0 t = (if t = 0 then 2 else 0) - (if t = -3 then 2 else 0) := by
  simp only [sector,abs_zero,mul_zero,add_zero,neg_zero,raw]
  have h := rest_reg 0 le_rfl K N
  rw [coeff_zero,base_mul le_rfl (core_safe 0 le_rfl) h.1,h.2,right_unit_list,← coeff_zero,core_coeff]

theorem OMA.solution : type_of% @OMA.S_mo_284115_c2.main := by
  intro p hp
  refine ⟨fun m => sector_order p m hp,?_⟩
  intro M hM N K q t hq
  unfold twice
  rw [Finset.sum_eq_single_of_mem 0 hM]
  · split
    next e => subst q;exact neutral p N K t
    next e =>
      apply sector_order _ _ hp
      simp
      omega
  · intro m _ h
    apply sector_order _ _ hp
    have h1 : 1 ≤ |m| := by have := abs_pos.mpr h;omega
    rw [← sq_abs m]
    have h2 : |m| ≤ |m|^2 := by nlinarith only [h1]
    nlinarith only [hq,h1,h2,mul_le_mul_of_nonneg_right hp (sq_nonneg |m|)]
