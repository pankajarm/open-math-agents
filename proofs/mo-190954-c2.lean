import OMAStatements.S_mo_190954_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_190954_c2
variable {K P : Type} [Field K] [Algebra ℚ K] (C : CurveData K P) (p : P)

private lemma ord_pow {x : K} (hx : x ≠ 0) (n : ℕ) :
    C.ord p (x^n) = n * C.ord p x := by
  induction n with
  | zero => simp [C.constants p 1 one_ne_zero C.D.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ, C.mul p _ _ (pow_ne_zero _ hx) hx, ih, Nat.cast_succ]
    ring

private lemma ord_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    C.ord p (x/y) = C.ord p x - C.ord p y := by
  have h := C.mul p _ _ (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at h
  omega

private lemma minimum {F G H e : K} (he : e ≠ 0) (de : C.D e = 0)
    (h : F+G+H=e) (hf : F ≠ 0) :
    min 0 (min (C.ord p G) (C.ord p H)) ≤ C.ord p F := by
  let m := min 0 (min (C.ord p G) (C.ord p H))
  have h0 : m ≤ C.ord p e := by rw [C.constants p e he de]; exact min_le_left _ _
  have h1 : m ≤ C.ord p G := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : m ≤ C.ord p H := (min_le_right _ _).trans (min_le_right _ _)
  have hh := C.sub p (e-G) H m (C.sub p e G m (.inr h0) (.inr h1)) (.inr h2)
  rw [show e-G-H = F by rw [← h];ring] at hh
  exact hh.resolve_left hf

private lemma vanish {F G H e : K} (he : e ≠ 0) (de : C.D e = 0)
    (h : F+G+H=e) (hF : 0 < C.ord p F) (hG : 0 < C.ord p G)
    (hH : 0 < C.ord p H) : False := by
  have hz (x : K) (hx : 0 < C.ord p x) : x ≠ 0 → 1 ≤ C.ord p (-x) := by
    intro hn
    have h1 := C.constants p (-1) (neg_ne_zero.mpr one_ne_zero)
      (by rw [map_neg, C.D.map_one_eq_zero, neg_zero])
    rw [← neg_one_mul, C.mul p _ _ (neg_ne_zero.mpr one_ne_zero) hn, h1]
    omega
  have hneg (x : K) (hx : 0 < C.ord p x) : -x = 0 ∨ 1 ≤ C.ord p (-x) :=
    or_iff_not_imp_left.mpr fun hn => hz x hx (neg_ne_zero.mp hn)
  have hh := C.sub p (F- -G) (-H) 1 (C.sub p F (-G) 1 (.inr (by omega))
    (hneg _ hG)) (hneg _ hH)
  rw [sub_neg_eq_add,sub_neg_eq_add,h,C.constants p e he de] at hh
  exact (by omega : ¬ (1:ℤ) ≤ 0) (hh.resolve_left he)

private def W (F G : K) := C.D F * C.D (C.D G) - C.D G * C.D (C.D F)

private lemma cyclicW {F G H e : K} (he : C.D e = 0) (h : F+G+H=e) :
    W C G H = W C F G ∧ W C H F = W C F G := by
  have hh : H = e - F - G := by rw [← h]; ring
  rw [hh]
  unfold W
  simp only [map_sub, he, map_zero]
  constructor <;> ring

private lemma unequal {F H : K} (hf : F ≠ 0) (hh : H ≠ 0)
    (h1 : C.ord p F < C.ord p H) (h2 : C.ord p H < 0) : W C H F ≠ 0 := by
  have hdf : C.D F ≠ 0 := fun k => by have := C.constants p _ hf k; omega
  have hdh : C.D H ≠ 0 := fun k => by have := C.constants p _ hh k; omega
  intro hw
  let r := C.D H / C.D F
  have h0 : r ≠ 0 := div_ne_zero hdh hdf
  have dr : C.D r = 0 := by
    rw [show r = C.D H / C.D F from rfl, C.D.leibniz_div]
    unfold W at hw
    simp only [smul_eq_mul]
    rw [sub_eq_zero.mpr (sub_eq_zero.mp hw).symm, mul_zero]
  have h3 := C.constants p _ h0 dr
  have dk : C.D (H - r*F) = 0 := by
    rw [map_sub, C.D.leibniz, dr, smul_eq_mul, smul_zero, add_zero,
      show r*C.D F = C.D H from div_mul_cancel₀ _ hdf, sub_self]
  have hk : H - r*F = 0 ∨ C.ord p H ≤ C.ord p (H-r*F) := by
    by_cases e : H - r*F = 0
    · exact .inl e
    · exact .inr (by rw [C.constants p _ e dk];omega)
  have ht := C.sub p H (H-r*F) (C.ord p H) (.inr le_rfl) hk
  rw [sub_sub_cancel, C.mul p r F h0 hf,h3,zero_add] at ht
  exact h1.not_ge (ht.resolve_left (mul_ne_zero h0 hf))

private lemma lower {F G : K} (hf : F ≠ 0) (hg : G ≠ 0) (hw : W C F G ≠ 0)
    (k : ℤ) (hk : k = 1 ∨ k = 0 ∧ C.ord p F = 0 ∧ C.ord p G = 0) :
    C.ord p F + C.ord p G - 3*k ≤ C.ord p (W C F G) := by
  have aux (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
      (hh : k = 1 ∨ k = 0 ∧ C.ord p a = 0 ∧ C.ord p b = 0) :
      C.D a * C.D (C.D b) = 0 ∨
      C.ord p a + C.ord p b - 3*k ≤ C.ord p (C.D a * C.D (C.D b)) := by
    by_cases h : C.D a * C.D (C.D b) = 0
    · exact .inl h
    right
    have ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
    have h3 : C.D b ≠ 0 := fun e => h2 (by rw [e,map_zero])
    rw [C.mul p _ _ h1 h2]
    rcases hh with rfl | ⟨rfl,hu,hv⟩
    · have := C.loss p a ha h1
      have := C.loss p b hb h3
      have := C.loss p _ h3 h2
      omega
    · have hb' := C.regular p _ h3 h2 (C.regular p _ hb h3 hv.ge)
      have := C.regular p _ ha h1 hu.ge
      omega
  unfold W at hw ⊢
  exact (C.sub p _ _ _ (aux _ _ hf hg hk) (by
    rw [add_comm (C.ord p F)]
    exact aux _ _ hg hf (by tauto))).resolve_left hw

private lemma places {F G H e : K} (he : e ≠ 0) (de : C.D e = 0) (h : F+G+H=e)
    (hf : F ≠ 0) (hg : G ≠ 0)
    {X Y d u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v) (hd : u+v < d)
    (hF : C.ord p F = d*X) (hG : C.ord p G = d*Y) (hH : C.ord p H = u*X+v*Y) :
    (X = Y ∧ X < 0 ∧ C.ord p F < C.ord p H ∧ C.ord p H < 0) ∨
    (0 ≤ X ∧ 0 ≤ Y ∧ (X = 0 ∨ Y = 0)) := by
  have dpos : 0 < d := by omega
  by_cases pp : 0 ≤ X ∧ 0 ≤ Y
  · right
    refine ⟨pp.1,pp.2,?_⟩
    by_contra! ht
    have h1 : 1 ≤ X := by omega
    have h2 : 1 ≤ Y := by omega
    exact vanish C p he de h (by nlinarith) (by nlinarith)
      (by nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hv])
  left
  have hxy : X = Y := by
    rcases lt_trichotomy X Y with hl | hl | hl
    · have hx : X < 0 := by omega
      have ht := minimum C p he de h hf
      have hw : C.ord p F < min 0 (min (C.ord p G) (C.ord p H)) := by
        refine lt_min (by nlinarith) (lt_min (by nlinarith) ?_)
        nlinarith [mul_le_mul_of_nonneg_left hl.le hv, mul_lt_mul_of_neg_right hd hx]
      exact (ht.not_gt hw).elim
    · exact hl
    · have hy : Y < 0 := by omega
      have ht := minimum C p he de (show G+F+H=e by rw [add_comm G];exact h) hg
      have hw : C.ord p G < min 0 (min (C.ord p F) (C.ord p H)) := by
        refine lt_min (by nlinarith) (lt_min (by nlinarith) ?_)
        nlinarith [mul_le_mul_of_nonneg_left hl.le hu, mul_lt_mul_of_neg_right hd hy]
      exact (ht.not_gt hw).elim
  subst Y
  have hx : X < 0 := by omega
  rw [← add_mul] at hH
  exact ⟨rfl,hx,by rw [hF,hH]; exact mul_lt_mul_of_neg_right hd hx,
    by rw [hH];exact mul_neg_of_pos_of_neg hs hx⟩

private lemma obstruction {F G H e x y : K} (he : e ≠ 0) (de : C.D e = 0)
    (h : F+G+H=e) (hf : F ≠ 0) (hg : G ≠ 0) (hh : H ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hn : C.D x ≠ 0 ∨ C.D y ≠ 0)
    {d u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v) (hd : u+v < d)
    (hF : ∀ p, C.ord p F = d*C.ord p x) (hG : ∀ p, C.ord p G = d*C.ord p y)
    (hH : ∀ p, C.ord p H = u*C.ord p x + v*C.ord p y) :
    d ≤ 9 := by
  have cl (i : P) := places C i he de h hf hg hu hv hs hd (hF i) (hG i) (hH i)
  have hp : ∃ i, ¬(0 ≤ C.ord i x ∧ 0 ≤ C.ord i y) := by
    by_contra! he'
    exact hn.elim (fun h' => h' (C.complete x hx (fun i => (he' i).1)))
      (fun h' => h' (C.complete y hy (fun i => (he' i).2)))
  obtain ⟨i,hi⟩ := hp
  have ⟨_,hi',hi1,hi2⟩ := (cl i).resolve_right (fun t => hi ⟨t.1,t.2.1⟩)
  obtain ⟨h1,h2⟩ := cyclicW C de h
  have hw : W C F G ≠ 0 := by rw [← h2];exact unequal C i hf hh hi1 hi2
  let B := (W C F G * (x*y)^3)/(F*G*H)
  have hb : B ≠ 0 := div_ne_zero (mul_ne_zero hw (pow_ne_zero _ (mul_ne_zero hx hy)))
    (mul_ne_zero (mul_ne_zero hf hg) hh)
  have ordB (q : P) : C.ord q B = C.ord q (W C F G) + 3*(C.ord q x+C.ord q y)
      - (C.ord q F+C.ord q G+C.ord q H) := by
    unfold B
    rw [ord_div C q (mul_ne_zero hw (pow_ne_zero _ (mul_ne_zero hx hy)))
      (mul_ne_zero (mul_ne_zero hf hg) hh), C.mul q _ _ hw (pow_ne_zero _ (mul_ne_zero hx hy)),
      ord_pow C q (mul_ne_zero hx hy), C.mul q _ _ hx hy,
      C.mul q _ _ (mul_ne_zero hf hg) hh,C.mul q _ _ hf hg]
    norm_num
  have loG (q : P) := lower C q hg hh (by rw [h1];exact hw) 1 (.inl rfl)
  have loF (q : P) := lower C q hh hf (by rw [h2];exact hw) 1 (.inl rfl)
  by_contra! bad
  have bound (q : P) : 0 ≤ C.ord q B ∧ (C.ord q x < 0 → 0 < C.ord q B) := by
    have hg' := loG q
    have hf' := loF q
    rw [h1] at hg'
    rw [h2] at hf'
    rw [ordB]
    rcases cl q with ⟨eq,neg,_,_⟩ | ⟨xp,yp,z⟩
    · rw [← eq]
      have hm : d*C.ord q x ≤ 10*C.ord q x := mul_le_mul_of_nonpos_right (by omega) neg.le
      have hfq := hF q
      omega
    refine ⟨?_, fun h' => (xp.not_gt h').elim⟩
    by_cases z0 : C.ord q x = 0 ∧ C.ord q y = 0
    · have hff : C.ord q F = 0 := by rw [hF,z0.1,mul_zero]
      have hgg : C.ord q G = 0 := by rw [hG,z0.2,mul_zero]
      have hhh : C.ord q H = 0 := by rw [hH,z0.1,z0.2];ring
      linarith [lower C q hf hg hw 0 (.inr ⟨rfl,hff,hgg⟩)]
    rcases z with ex | ey
    · have hff : C.ord q F = 0 := by rw [hF,ex,mul_zero]
      omega
    · have hgg : C.ord q G = 0 := by rw [hG,ey,mul_zero]
      omega
  exact (bound i).2 hi' |>.ne' (C.constants i _ hb (C.complete B hb (fun q => (bound q).1)))

theorem OMA.solution : type_of% @OMA.S_mo_190954_c2.main := by
  intro L P _ _ C d u v h1 h2 a b c e x y ha hb hc he da db dc de hx hy hn h
  have H := obstruction C he de h (mul_ne_zero ha (pow_ne_zero d hx))
    (mul_ne_zero hb (pow_ne_zero d hy))
    (mul_ne_zero (mul_ne_zero hc (pow_ne_zero u hx)) (pow_ne_zero v hy))
    hx hy hn (d := d) (u := u) (v := v) (by omega) (by omega) (by omega) (by omega)
  have hF (p : P) : C.ord p (a*x^d) = d*C.ord p x := by
    rw [C.mul p _ _ ha (pow_ne_zero _ hx), C.constants p _ ha da, zero_add, ord_pow C p hx]
  have hG (p : P) : C.ord p (b*y^d) = d*C.ord p y := by
    rw [C.mul p _ _ hb (pow_ne_zero _ hy), C.constants p _ hb db, zero_add, ord_pow C p hy]
  have hH (p : P) : C.ord p (c*x^u*y^v) = u*C.ord p x + v*C.ord p y := by
    rw [C.mul p _ _ (mul_ne_zero hc (pow_ne_zero u hx)) (pow_ne_zero v hy),
      C.mul p _ _ hc (pow_ne_zero _ hx), C.constants p _ hc dc, zero_add,
      ord_pow C p hx, ord_pow C p hy]
  exact_mod_cast H hF hG hH
