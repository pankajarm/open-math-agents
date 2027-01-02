import OMAStatements.S_arxiv_2103_02115_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2103_02115_c2 Finset
open scoped Classical

namespace RankPairs

variable {A : Type} [Field A] [Fintype A] [DecidableEq A] {k : ℕ}

private theorem fermat (size : order A = 4*k+3) (x : A) (hx : x ≠ 0) :
    x^(4*k+2) = 1 := by
  let T : Finset A := univ.erase 0
  have mem (a : A) : a ∈ T ↔ a ≠ 0 := by simp [T]
  have nz (S : Finset A) (h : ∀ a ∈ S, a ≠ 0) : (∏ a ∈ S, a) ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S hne ih =>
      rw [prod_insert hne]
      exact mul_ne_zero (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
  have perm : (∏ a ∈ T, x*a) = ∏ a ∈ T, a := by
    refine prod_bij (fun a _ => x*a) (fun a ha => (mem _).mpr
      (mul_ne_zero hx ((mem a).mp ha))) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h
      exact mul_left_cancel₀ hx h
    · intro b hb
      exact ⟨x⁻¹*b, (mem _).mpr (mul_ne_zero (inv_ne_zero hx) ((mem _).mp hb)),
        by rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]⟩
  have hc : T.card = 4*k+2 := by
    unfold order at size
    unfold T
    rw [card_erase_of_mem (mem_univ _)]
    omega
  rw [prod_mul_distrib,prod_const,hc] at perm
  exact mul_right_cancel₀ (nz T (fun a ha => (mem a).mp ha)) (perm.trans (one_mul _).symm)

private theorem alternatives (size : order A = 4*k+3) (z : A) :
    (∃ y : A, y^2 = z) ∨ (∃ y : A, y^2 = -z) := by
  by_cases hz : z = 0
  · exact Or.inl ⟨0, by simp [hz]⟩
  have h : (z^(2*k+1))^2 = (1:A)^2 := by
    rw [← pow_mul,show (2*k+1)*2 = 4*k+2 by omega,fermat size z hz,one_pow]
  have t : (z^(k+1))^2 = z^(2*k+1)*z := by
    rw [← pow_mul,show (k+1)*2 = 2*k+1+1 by omega,pow_succ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact Or.inl ⟨_, by rw [t,h,one_mul]⟩
  · exact Or.inr ⟨_, by rw [t,h,neg_one_mul]⟩

private theorem squareSide (h2 : (2:A) ≠ 0) (size : order A = 4*k+3)
    (z : A) (hz : z ≠ 0) (t : A) (ht : t^2 = z) :
    fiber A z = 2 ∧ fiber A (-z) = 0 := by
  have tn : t ≠ 0 := by intro h; apply hz; rw [← ht,h]; simp
  have ne : t ≠ -t := by
    intro e
    apply mul_ne_zero h2 tn
    rw [two_mul, show t+t = 0 by exact eq_neg_iff_add_eq_zero.mp e]
  constructor
  · have eq : (univ.filter (fun a : A => a^2 = z)) = {t,-t} := by
      ext a
      simp [← ht,sq_eq_sq_iff_eq_or_eq_neg]
    unfold fiber; rw [eq, card_pair ne]
  · have eq : (univ.filter (fun a : A => a^2 = -z)) = ∅ := by
      ext a
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      intro ha
      have an : a ≠ 0 := by
        intro h
        subst a
        simp [hz] at ha
      have e1 : z^(2*k+1) = 1 := by
        rw [← ht, ← pow_mul,show 2*(2*k+1) = 4*k+2 by omega, fermat size t tn]
      have e2 : (-z)^(2*k+1) = 1 := by
        rw [← ha, ← pow_mul,show 2*(2*k+1) = 4*k+2 by omega, fermat size a an]
      have e3 : (-z)^(2*k+1) = -(z^(2*k+1)) := by
        rw [pow_succ,pow_mul,neg_sq,← pow_mul,mul_neg,← pow_succ]
      rw [e3,e1] at e2
      apply h2
      calc
        (2:A) = 1+1 := by ring
        _ = 0 := by exact eq_neg_iff_add_eq_zero.mp e2.symm
    unfold fiber
    rw [eq,card_empty]

private theorem fibers (h2 : (2:A) ≠ 0) (size : order A = 4*k+3)
    (z : A) : fiber A z + fiber A (-z) = 2 := by
  by_cases hz : z = 0
  · have e : (univ.filter (fun a : A => a^2 = 0)) = {0} := by
      ext a
      simp
    rw [hz,neg_zero]; unfold fiber; rw [e,card_singleton]
  rcases alternatives size z with ⟨t,ht⟩|⟨t,ht⟩
  · obtain ⟨e,g⟩ := squareSide h2 size z hz t ht
    omega
  · obtain ⟨e,g⟩ := squareSide h2 size (-z) (neg_ne_zero.mpr hz) t ht
    rw [neg_neg] at g
    omega

private theorem counts (h2 : (2:A) ≠ 0) (size : order A = 4*k+3) (C : Model) :
    affine A C + affine A (twist C) = 2 * order A ∧ traceAt A (twist C) = -traceAt A C := by
  have ht : affine A (twist C) =
      ∑ x : A, fiber A (-(x^3+(C.1:A)*x+C.2)) := by
    unfold affine
    apply Fintype.sum_bijective (fun x : A => -x) (Function.Involutive.bijective neg_neg)
    intro x
    congr 1
    simp [twist]
    ring
  have ea : affine A C + affine A (twist C) = 2 * order A := by
    rw [ht]
    unfold affine
    rw [← sum_add_distrib, sum_const_nat (m:=2) (fun x _ => fibers h2 size _),Nat.mul_comm]
    rfl
  refine ⟨ea, ?_⟩
  have ed : 4*((twist C).1:A)^3 + 27*((twist C).2:A)^2 =
      4*(C.1:A)^3 + 27*(C.2:A)^2 := by simp [twist]
  unfold traceAt
  rw [ed]
  split <;> omega

private theorem twiceTwist (C : Model) : twist (twist C) = C := by simp [twist]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem upper (T D x y : K) (_ht : 0 ≤ T) (hd : 0 ≤ D)
    (hx : -T ≤ x) (hx' : x ≤ T) (hy : -D ≤ y) (hy' : y ≤ D) : y*x ≤ T*D := by
  rcases le_total 0 x with h|h
  · exact (mul_le_mul_of_nonneg_right hy' h).trans
      ((mul_le_mul_of_nonneg_left hx' hd).trans_eq (mul_comm _ _))
  have a := mul_le_mul_of_nonneg_right (show -y ≤ D by linarith) (neg_nonneg.mpr h)
  have b := mul_le_mul_of_nonneg_left (show -x ≤ T by linarith) hd
  linarith only [a,b]

private noncomputable def lowScore (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (w : Model → K) (C : Model) : K :=
  if high C then 0 else w C * (traceAt F C : K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem splitSums (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (w : Model → K) (S : Finset Model) :
    weighted F S w rankZero + weighted F S w rankOne = ∑ C ∈ S, lowScore F w C := by
  unfold weighted
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro C _
  have ex : high C → ¬ rankZero C := by
    rintro ⟨P,Q,hP,_⟩ h0
    exact h0 ⟨P,hP⟩
  by_cases h : high C
  · simp [lowScore,h,ex h,rankOne]
  · by_cases h0 : rankZero C <;> simp [lowScore,h,h0,rankOne]

private theorem perCurve (h2 : (2:A) ≠ 0) (size : order A = 4*k+3)
    (w : Model → K) (C : Model) (D W : K) (hd : 0 ≤ D) (hw : 0 ≤ W)
    (u : 0 ≤ w C) (v : w C ≤ W) (d1 : w C - w (twist C) ≤ D)
    (u' : 0 ≤ w (twist C)) (v' : w (twist C) ≤ W) (d2 : w (twist C) - w C ≤ D) :
    lowScore A w C + lowScore A w (twist C) ≤
      (order A:K) * (D + if crosses C then W else 0) := by
  obtain ⟨ea,et⟩ := counts h2 size C
  have lo : -(order A:K) ≤ (traceAt A C:K) := by
    have hi : -(order A:ℤ) ≤ traceAt A C := by unfold traceAt; split <;> omega
    exact_mod_cast hi
  have up : (traceAt A C:K) ≤ (order A:K) := by
    have hi : traceAt A C ≤ (order A:ℤ) := by unfold traceAt; split <;> omega
    exact_mod_cast hi
  have a := upper _ D _ (w C - w (twist C)) (Nat.cast_nonneg _) hd lo up (by linarith) d1
  have b := upper _ W _ (w C) (Nat.cast_nonneg _) hw lo up (by linarith) v
  have c := upper _ W _ (-w (twist C)) (Nat.cast_nonneg _) hw lo up (by linarith) (by linarith)
  have dd : (0:K) ≤ (order A:K) * D := mul_nonneg (Nat.cast_nonneg _) hd
  unfold lowScore
  rw [et,Int.cast_neg]
  by_cases h : high C <;> by_cases t : high (twist C) <;>
    simp [h,t,crosses] <;> linarith only [a,b,c,dd]

private theorem aggregate (g : Model → K) (S : Finset Model) (q D W : K)
    (h : ∀ C ∈ S, g C ≤ q * (D + if crosses C then W else 0)) :
    (∑ C ∈ S, g C) ≤ q * (D*S.card + W*count S crosses) := by
  induction S using Finset.induction_on with
  | empty => simp [count]
  | @insert C S hn ih =>
    have h1 := h C (by simp)
    have h2 := ih (fun E hE => h E (by simp [hE]))
    rw [sum_insert hn,card_insert_of_notMem hn,Nat.cast_succ]
    have hc : C ∉ S.filter crosses := by simp [hn]
    unfold count at h2 ⊢
    rw [filter_insert]
    by_cases hC : crosses C
    · rw [if_pos hC,card_insert_of_notMem hc,Nat.cast_succ]
      rw [if_pos hC] at h1
      linarith only [h1,h2]
    · rw [if_neg hC]
      rw [if_neg hC] at h1
      linarith only [h1,h2]

end RankPairs

open RankPairs

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115_c2.main := by
  intro A _ _ _ h2 _ size
  obtain ⟨k,hk⟩ := size
  refine ⟨counts h2 hk, ?_⟩
  intro K _ _ _ S w D W M hd hw good h0 h1 B
  have clo : ∀ C ∈ S, twist C ∈ S := fun C h => (good C h).2.1
  have inv : (∑ C ∈ S, lowScore A w (twist C)) = ∑ C ∈ S, lowScore A w C := by
    exact sum_bij' (fun C _ => twist C) (fun C _ => twist C)
      clo clo (fun C _ => twiceTwist C) (fun C _ => twiceTwist C) (fun C _ => rfl)
  have upperSum := aggregate (fun C => lowScore A w C + lowScore A w (twist C))
      S (order A:K) D W (by
        intro C hc
        obtain ⟨_,ht,u,v,d1⟩ := good C hc
        obtain ⟨_,_,u',v',d2⟩ := good _ ht
        rw [twiceTwist] at d2
        exact perCurve h2 hk w C D W hd hw u v d1 u' v' d2)
  rw [sum_add_distrib,inv,← splitSums A w S] at upperSum
  have bound : B ≤ (order A : K) * (D*S.card + W*count S crosses) := by
    unfold B
    linarith only [upperSum,h0,h1]
  refine ⟨bound, ?_⟩
  intro large
  have pos : 0 < count S crosses := by
    by_contra hyp
    rw [show count S crosses = 0 by omega, Nat.cast_zero, mul_zero,add_zero] at bound
    exact (not_lt_of_ge bound) large
  obtain ⟨C,hC⟩ := card_pos.mp pos
  obtain ⟨mem,cross⟩ := mem_filter.mp hC
  have classify (E : Model) (low : ¬ high E) : rankZero E ∨ rankOne E := by
    by_cases z : rankZero E
    · exact .inl z
    · exact .inr ⟨z,low⟩
  unfold crosses at cross
  by_cases h : high C
  · exact ⟨C,mem,h,classify _ (fun e => cross ⟨fun _ => e,fun _ => h⟩)⟩
  · refine ⟨twist C,clo _ mem,?_,by rw [twiceTwist]; exact classify C h⟩
    by_contra e
    exact cross ⟨fun t => (h t).elim,fun t => (e t).elim⟩
