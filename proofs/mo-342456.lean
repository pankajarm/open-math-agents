import OMAStatements.S_mo_342456
import Mathlib

open Polynomial

namespace W220


noncomputable def tp : List ℚ → ℚ[X]
  | [] => 0
  | a :: as => C a + X * tp as

lemma tp_nil : tp [] = 0 := rfl
lemma tp_cons (a : ℚ) (as : List ℚ) : tp (a :: as) = C a + X * tp as := rfl

lemma hornerQ (q : ℚ) (L : List ℚ) : OMA.S_mo_342456.horner id q L = (tp L).eval q := by
  induction L with
  | nil => simp [OMA.S_mo_342456.horner, tp_nil]
  | cons a as ih => simp [OMA.S_mo_342456.horner, tp_cons, ih]

lemma hornerQR (q : ℚ) (L : List ℚ) :
    ((OMA.S_mo_342456.horner id q L : ℚ) : ℝ) = aeval (q : ℝ) (tp L) := by
  induction L with
  | nil => simp [OMA.S_mo_342456.horner, tp_nil]
  | cons a as ih => simp [OMA.S_mo_342456.horner, tp_cons, ih]

lemma natDegree_tp (L : List ℚ) : (tp L).natDegree ≤ L.length := by
  induction L with
  | nil => simp [tp_nil]
  | cons a as ih =>
    rw [tp_cons]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_mul_le).trans ?_
    simp only [List.length_cons]
    have := natDegree_X_le (R := ℚ)
    omega

lemma tp_append (L : List ℚ) (a : ℚ) : tp (L ++ [a]) = tp L + C a * X ^ L.length := by
  induction L with
  | nil => simp [tp_nil, tp_cons]
  | cons b L ih => simp only [List.cons_append, tp_cons, ih, List.length_cons]; ring

lemma tp_range (P : ℚ[X]) (n : ℕ) (hn : P.natDegree < n) :
    tp ((List.range n).map P.coeff) = P := by
  have : ∀ k, tp ((List.range k).map P.coeff) = ∑ i ∈ Finset.range k, C (P.coeff i) * X ^ i := by
    intro k
    induction k with
    | zero => simp [tp_nil]
    | succ k ih => rw [List.range_succ, List.map_append, List.map_singleton, tp_append, ih, Finset.sum_range_succ]; simp
  rw [this]
  conv_rhs => rw [as_sum_range' P n hn]
  simp [C_mul_X_pow_eq_monomial]

lemma pc_sound (p g h : List ℚ) (m : ℕ) (hc : OMA.S_mo_342456.productCheck p g h m = true) :
    tp p = tp g ^ m * tp h := by
  unfold OMA.S_mo_342456.productCheck at hc
  rw [List.all_eq_true] at hc
  have key : tp p - tp g ^ m * tp h = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : Fin (max p.length (m * g.length + h.length) + 1) => ((i : ℕ) : ℚ))
    · intro i j hij; simpa [Fin.ext_iff] using hij
    · intro i
      have := hc i (List.mem_range.mpr i.isLt)
      rw [beq_iff_eq, hornerQ, hornerQ, hornerQ] at this
      simp [this]
    · simp only [Fintype.card_fin]
      have h1 := natDegree_tp p; have h2 := natDegree_tp g; have h3 := natDegree_tp h
      have h4 : (tp g ^ m * tp h).natDegree ≤ m * g.length + h.length :=
        natDegree_mul_le.trans (add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h2)) h3)
      have := natDegree_sub_le (tp p) (tp g ^ m * tp h)
      omega
  exact sub_eq_zero.mp key

lemma pc_complete (p g h : List ℚ) (m : ℕ) (H : tp p = tp g ^ m * tp h) :
    OMA.S_mo_342456.productCheck p g h m = true := by
  unfold OMA.S_mo_342456.productCheck
  rw [List.all_eq_true]; intro i _
  rw [beq_iff_eq, hornerQ, hornerQ, hornerQ, H, eval_mul, eval_pow]

lemma mag_nonneg (B : ℚ) (hB : 0 ≤ B) (L : List ℚ) : 0 ≤ OMA.S_mo_342456.magnitude B L := by
  induction L with
  | nil => simp [OMA.S_mo_342456.magnitude]
  | cons a as ih => simp only [OMA.S_mo_342456.magnitude]; positivity

lemma var_nonneg (B : ℚ) (hB : 0 ≤ B) (L : List ℚ) : 0 ≤ OMA.S_mo_342456.variation B L := by
  induction L with
  | nil => simp [OMA.S_mo_342456.variation]
  | cons a as ih => simp only [OMA.S_mo_342456.variation]; have := mag_nonneg B hB as; positivity

lemma mag_bound (B : ℚ) (hB : 0 ≤ B) (L : List ℚ) (x : ℝ) (hx : |x| ≤ B) :
    |aeval x (tp L)| ≤ (OMA.S_mo_342456.magnitude B L : ℝ) := by
  induction L with
  | nil => simp [tp_nil, OMA.S_mo_342456.magnitude]
  | cons a as ih =>
    simp only [tp_cons, OMA.S_mo_342456.magnitude, map_add, map_mul, aeval_C, aeval_X,
      Rat.cast_add, Rat.cast_mul, Rat.cast_abs, eq_ratCast]
    calc _ ≤ |(a:ℝ)| + |x * aeval x (tp as)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_mul hx ih (abs_nonneg _) (by exact_mod_cast hB))

lemma var_bound (B : ℚ) (hB : 0 ≤ B) (L : List ℚ) (x y : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |aeval x (tp L) - aeval y (tp L)| ≤ (OMA.S_mo_342456.variation B L : ℝ) * |x - y| := by
  induction L with
  | nil => simp [tp_nil, OMA.S_mo_342456.variation]
  | cons a as ih =>
    simp only [tp_cons, OMA.S_mo_342456.variation, map_add, map_mul, aeval_C, aeval_X,
      Rat.cast_add, Rat.cast_mul, eq_ratCast]
    have e : (a:ℝ) + x * aeval x (tp as) - ((a:ℝ) + y * aeval y (tp as)) =
        (x - y) * aeval x (tp as) + y * (aeval x (tp as) - aeval y (tp as)) := by ring
    rw [e]
    have m1 := mag_bound B hB as x hx
    have hB' : (0:ℝ) ≤ B := by exact_mod_cast hB
    calc _ ≤ |(x - y) * aeval x (tp as)| + |y * (aeval x (tp as) - aeval y (tp as))| :=
          abs_add_le _ _
      _ = |x-y| * |aeval x (tp as)| + |y| * |aeval x (tp as) - aeval y (tp as)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |x-y| * (OMA.S_mo_342456.magnitude B as : ℝ) +
            B * ((OMA.S_mo_342456.variation B as : ℝ) * |x - y|) :=
          add_le_add (mul_le_mul_of_nonneg_left m1 (abs_nonneg _))
            (mul_le_mul hy ih (abs_nonneg _) hB')
      _ = _ := by ring

end W220

namespace W220
open Polynomial

lemma is_sound (L : List ℚ) (B a b : ℚ) (o : Ordering) (hB : 0 ≤ B) (ha : -B ≤ a) (hab : a ≤ b)
    (hb : b ≤ B) (h : OMA.S_mo_342456.intervalSign L B a b = some o) (x : ℝ) (hx1 : (a:ℝ) ≤ x)
    (hx2 : x ≤ b) :
    (o = .gt ∧ 0 < aeval x (tp L)) ∨ (o = .lt ∧ aeval x (tp L) < 0) := by
  unfold OMA.S_mo_342456.intervalSign at h
  dsimp only at h
  have hv := hornerQR a L
  have ha' : (-B : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ B := by exact_mod_cast hb
  have hlip := var_bound B hB L x a (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hd : |x - a| ≤ (b:ℝ) - a := by rw [abs_of_nonneg (by linarith)]; linarith
  have V0 : (0:ℝ) ≤ OMA.S_mo_342456.variation B L := by exact_mod_cast var_nonneg B hB L
  have hm : (OMA.S_mo_342456.variation B L : ℝ) * |x - a| ≤
      (OMA.S_mo_342456.variation B L : ℝ) * (b - a) := mul_le_mul_of_nonneg_left hd V0
  have hl2 := abs_le.mp hlip
  split_ifs at h with h1 h2
  · left; refine ⟨(Option.some.inj h).symm, ?_⟩
    have h1' : ((OMA.S_mo_342456.variation B L * (b - a) : ℚ) : ℝ) <
      ((OMA.S_mo_342456.horner id a L : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h1'; rw [hv] at h1'
    linarith [hl2.1, hl2.2]
  · right; refine ⟨(Option.some.inj h).symm, ?_⟩
    have h2' : ((OMA.S_mo_342456.horner id a L : ℚ) : ℝ) <
      ((-(OMA.S_mo_342456.variation B L * (b - a)) : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at h2'; rw [hv] at h2'
    linarith [hl2.1, hl2.2]

lemma is_some (L : List ℚ) (B a b : ℚ)
    (h : OMA.S_mo_342456.variation B L * (b - a) < |OMA.S_mo_342456.horner id a L|) :
    (OMA.S_mo_342456.intervalSign L B a b).isSome = true := by
  unfold OMA.S_mo_342456.intervalSign
  dsimp only
  split_ifs with h1 h2
  · rfl
  · rfl
  · exfalso
    rcases abs_cases (OMA.S_mo_342456.horner id a L) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;>
      linarith

lemma is_some_real (L : List ℚ) (B a b : ℚ) (x : ℝ) (hx : (a : ℝ) = x)
    (h : (OMA.S_mo_342456.variation B L : ℝ) * (b - a) < |aeval x (tp L)|) :
    (OMA.S_mo_342456.intervalSign L B a b).isSome = true := by
  apply is_some
  have := hornerQR a L
  rw [hx] at this
  rw [← this] at h
  exact_mod_cast h

/-- near a nonzero point, short intervals certify. -/
lemma near (L : List ℚ) (B : ℚ) (hB : 0 ≤ B) (r : ℝ) (hr : aeval r (tp L) ≠ 0) :
    ∃ δ > 0, ∀ a b : ℚ, (a : ℝ) ≤ r → r ≤ b → (b : ℝ) - a < δ → |(a:ℝ)| ≤ B → |r| ≤ B →
      (OMA.S_mo_342456.intervalSign L B a b).isSome = true := by
  set V : ℝ := (OMA.S_mo_342456.variation B L : ℝ)
  have V0 : 0 ≤ V := by simp only [V]; exact_mod_cast var_nonneg B hB L
  set c := |aeval r (tp L)|
  have c0 : 0 < c := abs_pos.mpr hr
  refine ⟨c / (2 * V + 1), by positivity, ?_⟩
  intro a b har hrb hba haB hrB
  apply is_some_real L B a b a rfl
  have hl := var_bound B hB L r a hrB haB
  have hd : |r - a| ≤ c / (2 * V + 1) := by rw [abs_of_nonneg (by linarith)]; linarith
  have h1 : V * |r - a| ≤ V * (c / (2 * V + 1)) := mul_le_mul_of_nonneg_left hd V0
  have h2 : V * ((b:ℝ) - a) ≤ V * (c / (2 * V + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) V0
  have h3 : 2 * (V * (c / (2 * V + 1))) < c := by
    rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have h4 : c - |aeval (a:ℝ) (tp L)| ≤ |aeval r (tp L) - aeval (a:ℝ) (tp L)| := by
    have := abs_sub_abs_le_abs_sub (aeval r (tp L)) (aeval (a:ℝ) (tp L)); linarith
  linarith

lemma grid_le (b B : ℚ) (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (hbB : b ≤ B) :
    b ≤ OMA.S_mo_342456.grid b B n k ∧ OMA.S_mo_342456.grid b B n k ≤ B := by
  unfold OMA.S_mo_342456.grid
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hk' : (k:ℚ) ≤ n := by exact_mod_cast hk
  constructor
  · have : 0 ≤ (B - b) * k / n := by apply div_nonneg; apply mul_nonneg <;> linarith [(Nat.cast_nonneg k : (0:ℚ) ≤ k)]; linarith
    linarith
  · have : (B - b) * k / n ≤ B - b := by
      rw [div_le_iff₀ hn']; nlinarith
    linarith

lemma grid_mono (b B : ℚ) (n k : ℕ) (hn : 0 < n) (hbB : b ≤ B) :
    OMA.S_mo_342456.grid b B n k ≤ OMA.S_mo_342456.grid b B n (k + 1) := by
  unfold OMA.S_mo_342456.grid
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have : (B - b) * k / n ≤ (B - b) * ((k + 1 : ℕ) : ℚ) / n := by
    apply div_le_div_of_nonneg_right _ hn'.le
    apply mul_le_mul_of_nonneg_left _ (by linarith); push_cast; linarith
  linarith

lemma tail_sound (L : List ℚ) (B b : ℚ) (n : ℕ) (hB : 0 ≤ B) (hb : -B ≤ b) (hbB : b ≤ B)
    (hn : 0 < n) (ht : OMA.S_mo_342456.tailCheck L B b n = true) (x : ℝ) (hx1 : (b:ℝ) ≤ x)
    (hx2 : x ≤ B) : aeval x (tp L) ≠ 0 := by
  unfold OMA.S_mo_342456.tailCheck at ht
  rw [List.all_eq_true] at ht
  have cell : ∀ k, k < n → ∀ y : ℝ, (OMA.S_mo_342456.grid b B n k : ℝ) ≤ y →
      y ≤ (OMA.S_mo_342456.grid b B n (k+1) : ℝ) → aeval y (tp L) ≠ 0 := by
    intro k hk y hy1 hy2
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (ht k (List.mem_range.mpr hk))
    have g1 := grid_le b B n k hn hk.le hbB
    have g2 := grid_le b B n (k+1) hn hk hbB
    rcases is_sound L B _ _ o hB (by linarith) (grid_mono b B n k hn hbB) g2.2 ho y hy1 hy2 with
      ⟨_, h⟩ | ⟨_, h⟩
    · exact ne_of_gt h
    · exact ne_of_lt h
  have key : ∀ k, k ≤ n → ∀ y : ℝ, (b:ℝ) ≤ y → y ≤ (OMA.S_mo_342456.grid b B n k : ℝ) →
      aeval y (tp L) ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro _ y hy1 hy2
      apply cell 0 hn y
      · simpa [OMA.S_mo_342456.grid] using hy1
      · have := grid_mono b B n 0 hn hbB
        have h' : (OMA.S_mo_342456.grid b B n 0 : ℝ) ≤ OMA.S_mo_342456.grid b B n (0+1) := by
          exact_mod_cast this
        linarith
    | succ k ih =>
      intro hk y hy1 hy2
      by_cases hy : y ≤ (OMA.S_mo_342456.grid b B n k : ℝ)
      · exact ih (by omega) y hy1 hy
      · exact cell k (by omega) y (by linarith) hy2
  apply key n le_rfl x hx1
  have : OMA.S_mo_342456.grid b B n n = B := by
    unfold OMA.S_mo_342456.grid
    have : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp; ring
  rw [this]; exact hx2

end W220

namespace W220
open Polynomial

lemma tail_exists (L : List ℚ) (B b : ℚ) (hB : 0 ≤ B) (hbB : b ≤ B)
    (hz : ∀ x : ℝ, (b:ℝ) ≤ x → x ≤ B → aeval x (tp L) ≠ 0) :
    ∃ n, 0 < n ∧ OMA.S_mo_342456.tailCheck L B b n = true := by
  have hbB' : (b:ℝ) ≤ B := by exact_mod_cast hbB
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := (b:ℝ)) (b := (B:ℝ))).exists_isMinOn
    ⟨b, le_rfl, hbB'⟩ (f := fun x => |aeval x (tp L)|) (by fun_prop)
  set μ := |aeval x0 (tp L)|
  have μ0 : 0 < μ := abs_pos.mpr (hz x0 hx0.1 hx0.2)
  set V : ℝ := (OMA.S_mo_342456.variation B L : ℝ) with hV
  have V0 : 0 ≤ V := by simp only [V]; exact_mod_cast var_nonneg B hB L
  set n := ⌈V * (B - b) / μ⌉₊ + 1
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnb : V * (B - b) / μ < n := by
    have := Nat.le_ceil (V * (B - b) / μ); simp only [n]; push_cast; linarith
  refine ⟨n, hn, ?_⟩
  unfold OMA.S_mo_342456.tailCheck
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  have g1 := grid_le b B n k hn hk.le hbB
  apply is_some_real L B _ _ _ rfl
  have e : OMA.S_mo_342456.grid b B n (k + 1) - OMA.S_mo_342456.grid b B n k = (B - b) / n := by
    unfold OMA.S_mo_342456.grid; push_cast; ring
  have e' : ((OMA.S_mo_342456.grid b B n (k + 1) : ℚ) : ℝ) - (OMA.S_mo_342456.grid b B n k : ℚ)
      = ((B:ℝ) - b) / n := by
    rw [← Rat.cast_sub, e]; push_cast; ring
  rw [e']
  have hm := hmin (show ((OMA.S_mo_342456.grid b B n k : ℚ) : ℝ) ∈ Set.Icc (b:ℝ) B from
    ⟨by exact_mod_cast g1.1, by exact_mod_cast g1.2⟩)
  simp only [Set.mem_ofPred_eq] at hm
  rw [← hV]
  have : V * ((B:ℝ) - b) / n < μ := by
    rw [div_lt_iff₀ hn']; rw [div_lt_iff₀ μ0] at hnb; linarith
  rw [mul_div_assoc'] ; linarith

lemma coeffList_rev (P : ℤ[X]) (h : P ≠ 0) :
    P.coeffList.reverse = (List.range (P.natDegree + 1)).map P.coeff := by
  rw [coeffList, withBotSucc_degree_eq_natDegree_add_one h, List.map_reverse, List.reverse_reverse]

lemma intlist (P : ℤ[X]) :
    tp ((P.coeffList.reverse).map (Int.cast : ℤ → ℚ)) = P.map (Int.castRingHom ℚ) := by
  by_cases h : P = 0
  · subst h; simp [tp_nil]
  rw [coeffList_rev P h, List.map_map]
  have : ((Int.cast : ℤ → ℚ) ∘ P.coeff) = (P.map (Int.castRingHom ℚ)).coeff := by
    ext i; simp [coeff_map]
  rw [this]
  apply tp_range
  have := natDegree_map_le (f := Int.castRingHom ℚ) (p := P)
  omega

lemma evalconv (P : ℤ[X]) (x : ℝ) :
    P.eval₂ (Int.castRingHom ℝ) x = aeval x (P.map (Int.castRingHom ℚ)) := by
  rw [aeval_def, eval₂_map]
  congr 1

lemma listsum (f : ℕ → ℤ) (k : ℕ) :
    (((List.range k).map f).map Int.natAbs).sum = ∑ i ∈ Finset.range k, (f i).natAbs := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

lemma rootbound (P : ℤ[X]) (h : P ≠ 0) (x : ℝ) (hx : P.eval₂ (Int.castRingHom ℝ) x = 0) :
    |x| < (OMA.S_mo_342456.rootLimit P.coeffList.reverse : ℝ) := by
  set Q := P.map (Int.castRingHom ℝ)
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr h
  have hroot : Q.IsRoot x := by rw [IsRoot.def, eval_map]; exact hx
  have hc := IsRoot.norm_lt_cauchyBound hQ hroot
  have hdeg : Q.natDegree = P.natDegree := natDegree_map_eq_of_injective (RingHom.injective_int _) P
  set S : NNReal := ∑ i ∈ Finset.range (P.natDegree + 1), ‖Q.coeff i‖₊
  have hlc : 1 ≤ ‖Q.leadingCoeff‖₊ := by
    have : Q.leadingCoeff = (P.leadingCoeff : ℝ) := by
      simp only [Q]; rw [leadingCoeff_map_of_injective (RingHom.injective_int _)]; simp
    rw [this, ← NNReal.coe_le_coe]
    simp only [NNReal.coe_one, coe_nnnorm, Real.norm_eq_abs]
    have : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h
    have h1 : (1:ℤ) ≤ |P.leadingCoeff| := Int.one_le_abs this
    exact_mod_cast h1
  have hcb : cauchyBound Q ≤ S + 1 := by
    unfold cauchyBound
    gcongr
    refine (div_le_self (by positivity) hlc).trans ?_
    apply Finset.sup_le
    intro i hi
    simp only [S]
    refine Finset.single_le_sum (f := fun i => ‖Q.coeff i‖₊) (fun _ _ => by positivity) ?_
    rw [Finset.mem_range] at hi ⊢; omega
  have h2 : ‖x‖₊ < S + 1 := lt_of_lt_of_le hc hcb
  have h3 : |x| < (S : ℝ) + 1 := by
    have := (NNReal.coe_lt_coe.mpr h2); simpa using this
  have h4 : (S : ℝ) = ∑ i ∈ Finset.range (P.natDegree + 1), ((P.coeff i).natAbs : ℝ) := by
    simp only [S, NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs, Q, coeff_map, eq_intCast,
      Nat.cast_natAbs]
    push_cast; rfl
  unfold OMA.S_mo_342456.rootLimit
  rw [coeffList_rev P h, listsum]
  push_cast
  rw [← h4]; linarith

end W220

namespace W220
open Polynomial

lemma sound (p f : ℤ[X]) (r : ℝ)
    (hr : IsGreatest {x : ℝ | p.eval₂ (Int.castRingHom ℝ) x = 0} r) (hp : p ≠ 0)
    (c : OMA.S_mo_342456.Certificate) (s : Ordering)
    (hc : OMA.S_mo_342456.checkCertificate p.coeffList.reverse f.coeffList.reverse c = some s) :
    OMA.S_mo_342456.HasSign (f.eval₂ (Int.castRingHom ℝ) r) s := by
  obtain ⟨a, b, n, m, g, h, q⟩ := c
  unfold OMA.S_mo_342456.checkCertificate at hc
  dsimp only at hc
  split at hc
  rotate_left
  · cases hc
  rename_i hcond
  obtain ⟨ha, hab, hb, hn, hm, hpc, hsg, hhs, ht⟩ := hcond
  have hB : 0 ≤ OMA.S_mo_342456.rootLimit p.coeffList.reverse := by
    unfold OMA.S_mo_342456.rootLimit; positivity
  have hP := pc_sound _ _ _ _ hpc
  rw [intlist] at hP
  have hPx : ∀ x : ℝ, p.eval₂ (Int.castRingHom ℝ) x = aeval x (tp g) ^ m * aeval x (tp h) := by
    intro x; rw [evalconv, hP]; simp
  have hsg' : aeval (a:ℝ) (tp g) * aeval (b:ℝ) (tp g) < 0 := by
    rw [← hornerQR, ← hornerQR]; exact_mod_cast hsg
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  have hcont : ContinuousOn (fun x : ℝ => aeval x (tp g)) (Set.Icc (a:ℝ) b) := by fun_prop
  obtain ⟨c, hc1, hc2⟩ : ∃ c ∈ Set.Ioo (a:ℝ) b, aeval c (tp g) = 0 := by
    rcases lt_or_gt_of_ne (show aeval (a:ℝ) (tp g) ≠ 0 by intro e; rw [e] at hsg'; simp at hsg')
      with h1 | h1
    · have h2 : 0 < aeval (b:ℝ) (tp g) := by
        by_contra h3; push Not at h3; nlinarith
      exact intermediate_value_Ioo hab'.le hcont ⟨h1, h2⟩
    · have h2 : aeval (b:ℝ) (tp g) < 0 := by
        by_contra h3; push Not at h3; nlinarith
      exact intermediate_value_Ioo' hab'.le hcont ⟨h2, h1⟩
  have hcr : c ≤ r := hr.2 (show p.eval₂ (Int.castRingHom ℝ) c = 0 by
    rw [hPx, hc2]; simp [hm.ne'])
  have hrB := rootbound p hp r hr.1
  have hrb : r < b := by
    by_contra hrb; push Not at hrb
    have hb' : -OMA.S_mo_342456.rootLimit p.coeffList.reverse ≤ b := by linarith
    have := tail_sound _ _ _ _ hB hb' hb hn ht r hrb (le_of_lt (lt_of_abs_lt hrB))
    rw [intlist, ← evalconv] at this
    exact this hr.1
  have hra : (a:ℝ) ≤ r := by linarith [hc1.1]
  have hhr : aeval r (tp h) ≠ 0 := by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hhs
    rcases is_sound h _ a b o hB ha hab.le hb ho r hra hrb.le with ⟨_, e⟩ | ⟨_, e⟩
    · exact ne_of_gt e
    · exact ne_of_lt e
  have hgr : aeval r (tp g) = 0 := by
    have := hPx r; rw [hr.1] at this
    rcases mul_eq_zero.mp this.symm with e | e
    · exact pow_eq_zero_iff hm.ne' |>.mp e
    · exact absurd e hhr
  split at hc
  · rename_i hpf
    cases hc
    have hF := pc_sound _ _ _ _ hpf
    rw [intlist] at hF
    show f.eval₂ (Int.castRingHom ℝ) r = 0
    rw [evalconv, hF]; simp [hgr]
  · rcases is_sound _ _ a b s hB ha hab.le hb hc r hra hrb.le with ⟨e1, e⟩ | ⟨e1, e⟩
    · subst e1; show 0 < f.eval₂ (Int.castRingHom ℝ) r
      rw [evalconv, ← intlist]; exact e
    · subst e1; show f.eval₂ (Int.castRingHom ℝ) r < 0
      rw [evalconv, ← intlist]; exact e

end W220

namespace W220
open Polynomial

lemma exist (p f : ℤ[X]) (r : ℝ)
    (hr : IsGreatest {x : ℝ | p.eval₂ (Int.castRingHom ℝ) x = 0} r) (hp : p ≠ 0) :
    ∃ c s, OMA.S_mo_342456.checkCertificate p.coeffList.reverse f.coeffList.reverse c = some s := by
  set B := OMA.S_mo_342456.rootLimit p.coeffList.reverse with hBdef
  have hB : 0 ≤ B := by rw [hBdef]; unfold OMA.S_mo_342456.rootLimit; positivity
  have hrB : |r| < B := rootbound p hp r hr.1
  set P := p.map (Int.castRingHom ℚ) with hPdef
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hp
  have hPr : aeval r P = 0 := by rw [← evalconv]; exact hr.1
  have hint : IsIntegral ℚ r := (IsAlgebraic.isIntegral ⟨P, hP0, hPr⟩)
  have hgirr := minpoly.irreducible hint
  have hgdvd : minpoly ℚ r ∣ P := minpoly.dvd ℚ r hPr
  have hfin : FiniteMultiplicity (minpoly ℚ r) P :=
    finiteMultiplicity_of_degree_pos_of_monic (minpoly.degree_pos hint) (minpoly.monic hint) hP0
  obtain ⟨h0, hPeq, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hm : 0 < multiplicity (minpoly ℚ r) P := by
    rcases Nat.eq_zero_or_pos (multiplicity (minpoly ℚ r) P) with h | h
    · exfalso; apply hnd; rw [h, pow_zero, one_mul] at hPeq; rw [← hPeq]; exact hgdvd
    · exact h
  have hh0 : aeval r h0 ≠ 0 := fun h' => hnd (minpoly.dvd ℚ r h')
  -- sign change
  set gR := (minpoly ℚ r).map (algebraMap ℚ ℝ)
  have hgR : gR.IsRoot r := by
    rw [IsRoot.def, eval_map, ← aeval_def]; exact minpoly.aeval ℚ r
  set k := gR /ₘ (X - C r)
  have hk : gR = (X - C r) * k := (mul_divByMonic_eq_iff_isRoot.mpr hgR).symm
  have hkr : k.eval r ≠ 0 := by
    intro hk0
    have hsep : gR.Separable := (Irreducible.separable hgirr).map
    have hsq := hsep.squarefree
    obtain ⟨k', hk'⟩ := dvd_iff_isRoot.mpr hk0
    have : (X - C r) * (X - C r) ∣ gR := ⟨k', by rw [hk, hk', mul_assoc]⟩
    exact not_isUnit_X_sub_C r (hsq _ this)
  have hgx : ∀ x : ℝ, aeval x (minpoly ℚ r) = (x - r) * k.eval x := by
    intro x; rw [aeval_def, ← eval_map]
    change gR.eval x = _
    rw [hk]; simp
  have hcf : Continuous (fun x : ℝ => k.eval x * k.eval r) := k.continuous.mul continuous_const
  obtain ⟨ε, hε, hεk⟩ := Metric.continuous_iff.mp hcf r
    ((k.eval r) * (k.eval r)) (mul_self_pos.mpr hkr)
  have hkpos : ∀ x : ℝ, |x - r| < ε → 0 < k.eval x * k.eval r := by
    intro x hx
    have := hεk x (by rw [Real.dist_eq]; exact hx)
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  -- lists
  set gL := (List.range ((minpoly ℚ r).natDegree + 1)).map (minpoly ℚ r).coeff
  have hgL : tp gL = minpoly ℚ r := tp_range _ _ (by omega)
  set hL := (List.range (h0.natDegree + 1)).map h0.coeff
  have hhL : tp hL = h0 := tp_range _ _ (by omega)
  set pRat := p.coeffList.reverse.map (Int.cast : ℤ → ℚ)
  set fRat := f.coeffList.reverse.map (Int.cast : ℤ → ℚ)
  obtain ⟨δh, hδh, hnear⟩ := near hL B hB r (by rw [hhL]; exact hh0)
  obtain ⟨qL, δf, hδf, hfgood⟩ : ∃ qL : List ℚ, ∃ δf > 0, ∀ a b : ℚ, (a : ℝ) ≤ r → r ≤ b →
      (b : ℝ) - a < δf → |(a:ℝ)| ≤ B → |r| ≤ B →
      ∃ s, (if OMA.S_mo_342456.productCheck fRat gL qL 1 = true then some Ordering.eq
        else OMA.S_mo_342456.intervalSign fRat B a b) = some s := by
    by_cases hf : aeval r (tp fRat) = 0
    · have : minpoly ℚ r ∣ tp fRat := minpoly.dvd ℚ r hf
      obtain ⟨q0, hq0⟩ := this
      refine ⟨(List.range (q0.natDegree + 1)).map q0.coeff, 1, one_pos, ?_⟩
      intro a b _ _ _ _ _
      refine ⟨Ordering.eq, ?_⟩
      rw [if_pos]
      apply pc_complete
      rw [hq0, hgL, tp_range _ _ (by omega), pow_one]
    · obtain ⟨δ, hδ, hn⟩ := near fRat B hB r hf
      refine ⟨[], δ, hδ, ?_⟩
      intro a b h1 h2 h3 h4 h5
      split
      · exact ⟨_, rfl⟩
      · exact Option.isSome_iff_exists.mp (hn a b h1 h2 h3 h4 h5)
  set δ := min (min ε δh) (min δf (B - |r|))
  have hδ : 0 < δ := by
    simp only [δ, lt_min_iff]; refine ⟨⟨hε, hδh⟩, hδf, by linarith⟩
  have hδ1 : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δh := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ δf := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ B - |r| := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show r - δ / 2 < r by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show r < r + δ / 2 by linarith)
  have hr1 := neg_abs_le r
  have hr2 := le_abs_self r
  have hba : (b:ℝ) - a < δ := by linarith
  have haB : |(a:ℝ)| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrB' : |r| ≤ B := hrB.le
  -- tail
  have hbB : (b:ℝ) ≤ B := by linarith
  have hbB' : b ≤ B := by exact_mod_cast hbB
  obtain ⟨n, hn, htail⟩ := tail_exists pRat B b hB hbB' (by
    intro x hx1 hx2 hx0
    rw [intlist, ← evalconv] at hx0
    have := hr.2 hx0
    linarith)
  -- sign of g
  have hsg : (OMA.S_mo_342456.horner id a gL * OMA.S_mo_342456.horner id b gL : ℚ) < 0 := by
    have : ((OMA.S_mo_342456.horner id a gL * OMA.S_mo_342456.horner id b gL : ℚ) : ℝ) < 0 := by
      push_cast
      rw [hornerQR, hornerQR, hgL, hgx, hgx]
      have k1 := hkpos a (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have k2 := hkpos b (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have k3 : 0 < k.eval (a:ℝ) * k.eval (b:ℝ) := by
        have := mul_pos k1 k2
        have hsq : 0 < k.eval r * k.eval r := mul_self_pos.mpr hkr
        by_contra hc; push Not at hc
        nlinarith
      have k4 : ((a:ℝ) - r) * (b - r) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have := mul_neg_of_neg_of_pos k4 k3
      linarith [show ((a:ℝ) - r) * k.eval (a:ℝ) * (((b:ℝ) - r) * k.eval (b:ℝ)) =
        ((a:ℝ) - r) * (b - r) * (k.eval (a:ℝ) * k.eval (b:ℝ)) by ring]
    exact_mod_cast this
  refine ⟨(a, b, n, multiplicity (minpoly ℚ r) P, gL, hL, qL), ?_⟩
  unfold OMA.S_mo_342456.checkCertificate
  dsimp only
  rw [if_pos]
  · exact hfgood a b ha2.le hb1.le (by linarith) haB hrB'
  refine ⟨?_, ?_, hbB', hn, hm, ?_, hsg, ?_, htail⟩
  · have : (-B : ℝ) ≤ a := by linarith
    exact_mod_cast this
  · have : (a : ℝ) < b := by linarith
    exact_mod_cast this
  · apply pc_complete
    rw [intlist, hgL, hhL]; exact hPeq
  · exact hnear a b ha2.le hb1.le (by linarith) haB hrB'

end W220

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_342456.main := by
  intro p f r hr
  have hp : p ≠ 0 := by
    rintro rfl
    have := hr.2 (show r + 1 ∈ {x : ℝ | (0 : ℤ[X]).eval₂ (Int.castRingHom ℝ) x = 0} by simp)
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨c, s, hc⟩ := W220.exist p f r hr hp
    exact ⟨Encodable.encode c, s, by simp [OMA.S_mo_342456.exactSignStep, Encodable.encodek, hc]⟩
  · intro n s hns
    unfold OMA.S_mo_342456.exactSignStep at hns
    obtain ⟨c, _, hc⟩ := Option.bind_eq_some_iff.mp hns
    exact W220.sound p f r hr hp c s hc
