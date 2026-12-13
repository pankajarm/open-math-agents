import OMAStatements.S_mo_350906
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_350906

theorem sumRat_eq (l : List ℚ) : sumRat l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumRat, ih]

theorem shuffle_nil_right (u : WordXY) : shuffle u [] = [u] := by
  cases u <;> simp [shuffle]

theorem shuffle_cons_cons (a b : XY) (u v : WordXY) :
    shuffle (a :: u) (b :: v) = (shuffle u (b :: v)).map (a :: ·) ++ (shuffle (a :: u) v).map (b :: ·) := by
  simp [shuffle]

theorem splits_cons {α : Type} (a : α) (l : List α) :
    splits (a :: l) = ([], a :: l) :: (splits l).map (fun p => (a :: p.1, p.2)) := rfl

theorem shuffle_splits (u v : WordXY) (F : WordXY × WordXY → ℚ) :
    ((shuffle u v).map (fun w => ((splits w).map F).sum)).sum =
    ((splits u).map (fun p => ((splits v).map (fun q =>
      ((shuffle p.1 q.1).map (fun α => ((shuffle p.2 q.2).map (fun β => F (α, β))).sum)).sum)).sum)).sum := by
  induction u generalizing v F with
  | nil =>
    simp [shuffle, splits]
  | cons a u ihu =>
    induction v generalizing F with
    | nil =>
      simp [shuffle_nil_right, splits, shuffle]
    | cons b v ihv =>
      rw [shuffle_cons_cons]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, splits_cons,
        List.map_cons, List.sum_cons]
      have h1 := ihu (b :: v) (fun p => F (a :: p.1, p.2))
      have h2 := ihv (fun p => F (b :: p.1, p.2))
      simp only [splits_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at h1 h2
      simp only [List.sum_map_add, shuffle_nil_right, shuffle_cons_cons, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, shuffle] at h1 h2 ⊢
      rw [h1, h2]
      ring

theorem stuffle_nil_right (u : WordY) : stuffle u [] = [u] := by
  cases u <;> simp [stuffle]

theorem stuffle_cons_cons (a b : YIdx) (u v : WordY) :
    stuffle (a :: u) (b :: v) = (stuffle u (b :: v)).map (a :: ·) ++
      (stuffle (a :: u) v).map (b :: ·) ++ (stuffle u v).map (YIdx.add a b :: ·) := by
  simp [stuffle]

theorem stuffle_splits (u v : WordY) (F : WordY × WordY → ℚ) :
    ((stuffle u v).map (fun w => ((splits w).map F).sum)).sum =
    ((splits u).map (fun p => ((splits v).map (fun q =>
      ((stuffle p.1 q.1).map (fun α => ((stuffle p.2 q.2).map (fun β => F (α, β))).sum)).sum)).sum)).sum := by
  induction u generalizing v F with
  | nil =>
    simp [stuffle, splits]
  | cons a u ihu =>
    induction v generalizing F with
    | nil =>
      simp [stuffle_nil_right, splits]
    | cons b v ihv =>
      rw [stuffle_cons_cons]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, splits_cons,
        List.map_cons, List.sum_cons]
      have h1 := ihu (b :: v) (fun p => F (a :: p.1, p.2))
      have h2 := ihv (fun p => F (b :: p.1, p.2))
      have h3 := ihu v (fun p => F (YIdx.add a b :: p.1, p.2))
      simp only [splits_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at h1 h2 h3
      simp only [List.sum_map_add, stuffle_nil_right, stuffle_cons_cons, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, stuffle] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      ring

theorem deltaShuffle_mul (f g : Series XY) :
    deltaShuffle (mulSeries f g) = mulTensor (deltaShuffle f) (deltaShuffle g) := by
  funext uv
  have hm : mulSeries f g = fun w => ((splits w).map (fun p => f p.1 * g p.2)).sum := by
    funext w; simp [mulSeries, sumRat_eq]
  simp only [deltaShuffle, mulTensor, sumRat_eq, List.map_map, Function.comp_def]
  rw [hm, shuffle_splits (F := fun p => f p.1 * g p.2)]
  simp only [List.sum_map_mul_right, List.sum_map_mul_left]

theorem deltaStuffle_mul (f g : Series YIdx) :
    deltaStuffle (mulSeries f g) = mulTensor (deltaStuffle f) (deltaStuffle g) := by
  funext uv
  have hm : mulSeries f g = fun w => ((splits w).map (fun p => f p.1 * g p.2)).sum := by
    funext w; simp [mulSeries, sumRat_eq]
  simp only [deltaStuffle, mulTensor, sumRat_eq, List.map_map, Function.comp_def]
  rw [hm, stuffle_splits (F := fun p => f p.1 * g p.2)]
  simp only [List.sum_map_mul_right, List.sum_map_mul_left]

theorem mem_shuffle_length : ∀ (u v w : WordXY), w ∈ shuffle u v → w.length = u.length + v.length
  | [], v, w, h => by simp [shuffle] at h; simp [h]
  | a :: u, [], w, h => by simp [shuffle_nil_right] at h; simp [h]
  | a :: u, b :: v, w, h => by
    rw [shuffle_cons_cons] at h
    simp only [List.mem_append, List.mem_map] at h
    rcases h with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · have := mem_shuffle_length u (b :: v) w' hw'; simp [this]; omega
    · have := mem_shuffle_length (a :: u) v w' hw'; simp [this]; omega

theorem mem_stuffle_length : ∀ (u v w : WordY), w ∈ stuffle u v →
    u.length ≤ w.length ∧ v.length ≤ w.length
  | [], v, w, h => by simp [stuffle] at h; simp [h]
  | a :: u, [], w, h => by simp [stuffle_nil_right] at h; simp [h]
  | a :: u, b :: v, w, h => by
    rw [stuffle_cons_cons] at h
    simp only [List.mem_append, List.mem_map] at h
    rcases h with (⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩) | ⟨w', hw', rfl⟩
    · have := mem_stuffle_length u (b :: v) w' hw'; simp at this ⊢; omega
    · have := mem_stuffle_length (a :: u) v w' hw'; simp at this ⊢; omega
    · have := mem_stuffle_length u v w' hw'; simp at this ⊢; omega

theorem sum_zero_of {α : Type} (l : List α) (f : α → ℚ) (h : ∀ w ∈ l, f w = 0) :
    (l.map f).sum = 0 := by
  rw [List.map_congr_left h]; simp

theorem oneSeries_cons {α : Type} (a : α) (l : List α) : (oneSeries : Series α) (a :: l) = 0 := rfl

theorem oneSeries_ne_nil {α : Type} (l : List α) (h : l ≠ []) : (oneSeries : Series α) l = 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

theorem oneSeries_nil {α : Type} : (oneSeries : Series α) [] = 1 := rfl

theorem dShuffle_one : deltaShuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext ⟨u, v⟩
  simp only [deltaShuffle, pureTensor, sumRat_eq]
  rcases u with _ | ⟨a, u⟩
  · simp [shuffle, oneSeries_nil]
  · rw [oneSeries_cons, zero_mul]
    apply sum_zero_of
    intro w hw
    have := mem_shuffle_length _ _ _ hw
    rcases w with _ | ⟨c, w⟩
    · simp at this; omega
    · rfl

theorem dShuffle_gen (a : XY) : deltaShuffle (genSeries a) =
    addTensor (pureTensor (genSeries a) oneSeries) (pureTensor oneSeries (genSeries a)) := by
  funext ⟨u, v⟩
  simp only [deltaShuffle, pureTensor, addTensor, sumRat_eq]
  rcases u with _ | ⟨c, u⟩
  · simp [shuffle, oneSeries_nil, genSeries]
  rcases v with _ | ⟨d, v⟩
  · simp [shuffle_nil_right, oneSeries_nil, genSeries]
  · rw [oneSeries_cons, oneSeries_cons, zero_mul, mul_zero, add_zero]
    apply sum_zero_of
    intro w hw
    have := mem_shuffle_length _ _ _ hw
    simp only [genSeries]
    rw [if_neg]
    intro h; subst h; simp at this; omega

theorem dStuffle_one : deltaStuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext ⟨u, v⟩
  simp only [deltaStuffle, pureTensor, sumRat_eq]
  rcases u with _ | ⟨a, u⟩
  · simp [stuffle, oneSeries_nil]
  · rw [oneSeries_cons, zero_mul]
    apply sum_zero_of
    intro w hw
    have := mem_stuffle_length _ _ _ hw
    rcases w with _ | ⟨c, w⟩
    · simp at this
    · rfl

theorem range_sum_ind (k : Nat) (c d : YIdx) :
    ((List.range k).map (fun m => (if [c] = [yGen m] then (1:ℚ) else 0) *
        (if [d] = [yGen (k - 1 - m)] then 1 else 0))).sum =
      if YIdx.add c d = yGen k then 1 else 0 := by
  rcases c with ⟨c⟩
  rcases d with ⟨d⟩
  rw [← List.sum_toFinset _ List.nodup_range]
  have e : ∀ m ∈ (List.range k).toFinset, (if [(⟨c⟩ : YIdx)] = [yGen m] then (1:ℚ) else 0) *
        (if [(⟨d⟩ : YIdx)] = [yGen (k - 1 - m)] then 1 else 0) =
        if m = c ∧ c + d + 1 = k then 1 else 0 := by
    intro m hm
    simp only [List.mem_toFinset, List.mem_range] at hm
    simp only [yGen, List.cons.injEq, YIdx.mk.injEq, and_true]
    split_ifs <;> norm_num <;> omega
  rw [Finset.sum_congr rfl e]
  simp only [YIdx.add, yGen, YIdx.mk.injEq]
  by_cases h : c + d + 1 = k
  · rw [if_pos h]
    rw [Finset.sum_eq_single c]
    · simp [h]
    · intro b _ hb; simp [hb]
    · intro hc; exfalso; apply hc; simp; omega
  · rw [if_neg h]; simp [h]

theorem dStuffle_gen (k : Nat) : deltaStuffle (genSeries (yGen k)) = stuffleGenRHS k := by
  funext ⟨u, v⟩
  simp only [deltaStuffle, stuffleGenRHS, pureTensor, sumRat_eq]
  rcases u with _ | ⟨c, u⟩
  · simp [stuffle, oneSeries_nil, genSeries]
  rcases v with _ | ⟨d, v⟩
  · simp [stuffle_nil_right, oneSeries_nil, genSeries]
  rw [oneSeries_cons, oneSeries_cons, zero_mul, mul_zero, add_zero, zero_add, stuffle_cons_cons]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  rw [sum_zero_of _ _ (fun w hw => ?_), sum_zero_of _ _ (fun w hw => ?_), zero_add, zero_add]
  rotate_left
  · have := mem_stuffle_length _ _ _ hw
    have hw0 : w ≠ [] := by rintro rfl; simp at this
    simp [genSeries, hw0]
  · have := mem_stuffle_length _ _ _ hw
    have hw0 : w ≠ [] := by rintro rfl; simp at this
    simp [genSeries, hw0]
  by_cases huv : u = [] ∧ v = []
  · obtain ⟨rfl, rfl⟩ := huv
    simp only [stuffle, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have := range_sum_ind k c d
    simp only [genSeries] at this ⊢
    rw [this]; simp
  · rw [sum_zero_of _ _ (fun w hw => ?_), sum_zero_of _ _ (fun m _ => ?_)]
    · simp only [genSeries]
      by_cases hu : u = []
      · have hv : v ≠ [] := fun hv => huv ⟨hu, hv⟩
        simp [hv]
      · simp [hu]
    · have := mem_stuffle_length _ _ _ hw
      simp only [genSeries]; rw [if_neg]; intro h; simp at h
      obtain ⟨_, rfl⟩ := h
      exact huv (by simpa using this)

theorem encodeWord_nil : encodeWord [] = [] := rfl

theorem encodeWord_cons (g : YIdx) (w : WordY) :
    encodeWord (g :: w) = List.replicate g.pred XY.x ++ XY.y :: encodeWord w := by
  simp [encodeWord, encodeGen]

theorem encode_last (v : WordY) :
    (encodeWord v).reverse.head? = none ∨ (encodeWord v).reverse.head? = some XY.y := by
  induction v with
  | nil => left; rfl
  | cons g v ih =>
    rw [encodeWord_cons]
    simp only [List.reverse_append, List.reverse_cons, List.head?_append, List.append_assoc]
    rcases ih with h | h
    · right; rw [h]; simp
    · right; rw [h]; simp

theorem encode_ne_x (v : WordY) (L : WordXY) : encodeWord v ≠ L ++ [XY.x] := by
  intro h
  have := encode_last v
  rw [h] at this
  simp at this

theorem rep_y_inj : ∀ (m n : Nat) (A B : WordXY),
    List.replicate m XY.x ++ XY.y :: A = List.replicate n XY.x ++ XY.y :: B → m = n ∧ A = B
  | 0, 0, A, B, h => by simpa using h
  | 0, n + 1, A, B, h => by simp [List.replicate_succ] at h
  | m + 1, 0, A, B, h => by simp [List.replicate_succ] at h
  | m + 1, n + 1, A, B, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    have := rep_y_inj m n A B h
    exact ⟨by omega, this.2⟩

theorem encode_inj : ∀ (v w : WordY), encodeWord v = encodeWord w → v = w
  | [], [], _ => rfl
  | [], g :: w, h => by rw [encodeWord_cons, encodeWord_nil] at h; simp at h
  | g :: v, [], h => by rw [encodeWord_cons, encodeWord_nil] at h; simp at h
  | g :: v, g' :: w, h => by
    rw [encodeWord_cons, encodeWord_cons] at h
    obtain ⟨h1, h2⟩ := rep_y_inj _ _ _ _ h
    rw [encode_inj v w h2]
    cases g; cases g'; simp_all

theorem part3 (w : WordY) (k : Nat) :
    piYtilde (fun u => if u = encodeWord w ++ List.replicate k XY.x then 1 else 0) =
        if k = 0 then (fun v => if v = w then 1 else 0) else zeroSeries := by
  funext v
  simp only [piYtilde]
  rcases k with _ | k
  · simp only [List.replicate_zero, List.append_nil, if_true]
    by_cases h : v = w
    · simp [h]
    · rw [if_neg h, if_neg (fun h' => h (encode_inj _ _ h'))]
  · rw [if_neg (Nat.succ_ne_zero k), if_neg]
    · rfl
    · rw [List.replicate_succ', ← List.append_assoc]; exact encode_ne_x _ _

theorem mul_one_s {α : Type} (f : Series α) : mulSeries f oneSeries = f := by
  funext w
  simp only [mulSeries, sumRat_eq]
  induction w generalizing f with
  | nil => simp [splits, oneSeries_nil]
  | cons a w ih =>
    rw [splits_cons, List.map_cons, List.sum_cons, List.map_map]
    have := ih (fun l => f (a :: l))
    simp only [Function.comp_def] at this ⊢
    rw [this]; simp [oneSeries_cons]

theorem one_mul_s {α : Type} (f : Series α) : mulSeries oneSeries f = f := by
  funext w
  simp only [mulSeries, sumRat_eq]
  rcases w with _ | ⟨a, w⟩
  · simp [splits, oneSeries_nil]
  · rw [splits_cons, List.map_cons, List.sum_cons, List.map_map]
    simp [Function.comp_def, oneSeries_cons, oneSeries_nil]

theorem zero_mul_s {α : Type} (f : Series α) : mulSeries zeroSeries f = zeroSeries := by
  funext w; simp [mulSeries, zeroSeries, sumRat_eq]

theorem mul_zero_s {α : Type} (f : Series α) : mulSeries f zeroSeries = zeroSeries := by
  funext w; simp [mulSeries, zeroSeries, sumRat_eq]

theorem corr_one : corrTerm (oneSeries : Series XY) = zeroSeries := by
  funext w
  simp only [corrTerm, zeroSeries]
  split_ifs
  · rw [oneSeries_ne_nil _ (by simp), zero_mul]
  · rfl

theorem piYtilde_one : piYtilde (oneSeries : Series XY) = oneSeries := by
  funext w
  rcases w with _ | ⟨g, w⟩
  · rfl
  · simp only [piYtilde, encodeWord_cons, oneSeries_cons]
    cases h : List.replicate g.pred XY.x ++ XY.y :: encodeWord w with
    | nil => simp at h
    | cons a l => rfl

theorem pow_fst_zero (c : Series YIdx) (k : Nat) :
    (powDualSeries ((zeroSeries, c) : DualSeries YIdx) (k + 1)).1 = zeroSeries := by
  simp [powDualSeries, mulDualSeries, zero_mul_s]

theorem pow_snd_zero (c : Series YIdx) (k : Nat) :
    (powDualSeries ((zeroSeries, c) : DualSeries YIdx) (k + 2)).2 = zeroSeries := by
  rw [show k + 2 = (k + 1) + 1 from rfl]
  simp only [powDualSeries.eq_2 _ (k + 1), mulDualSeries]
  rw [pow_fst_zero, zero_mul_s, mul_zero_s]
  funext w; simp [addSeries, zeroSeries]

theorem pow_one_eq (c : Series YIdx) :
    powDualSeries ((zeroSeries, c) : DualSeries YIdx) 1 = (zeroSeries, c) := by
  simp only [powDualSeries, mulDualSeries, oneDualSeries, mul_one_s, mul_zero_s, zero_mul_s]
  congr 1
  funext w; simp [addSeries, zeroSeries]

theorem exp_eq (c : Series YIdx) (hc : c [] = 0) :
    expDualSeries ((zeroSeries, c) : DualSeries YIdx) = (oneSeries, c) := by
  simp only [expDualSeries]
  congr 1
  · funext w
    rw [sumRat_eq, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
      sum_zero_of _ _ (fun k _ => by simp [pow_fst_zero, zeroSeries])]
    simp [powDualSeries, oneDualSeries, factNat]
  · funext w
    rw [sumRat_eq, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rcases w with _ | ⟨a, w⟩
    · simp [powDualSeries, oneDualSeries, zeroSeries, hc]
    · simp only [List.length_cons]
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
        sum_zero_of _ _ (fun k _ => by simp [pow_snd_zero, zeroSeries])]
      have := congrArg (fun p => p.2 (a :: w)) (pow_one_eq c)
      simp only at this
      have h0 : (powDualSeries ((zeroSeries, c) : DualSeries YIdx) 0).2 (a :: w) = 0 := rfl
      simp [factNat, this, h0]

theorem corr_nil (f : Series XY) : corrTerm f [] = 0 := by
  simp [corrTerm, isY1PowerGe2]

theorem eds_eq (f : Series XY) : edsMapDual (oneSeries, f) = (oneSeries, piY f) := by
  simp only [edsMapDual, gammaFactorDual, corr_one]
  rw [exp_eq _ (corr_nil f)]
  simp only [mulDualSeries, piYtilde_one, one_mul_s, mul_one_s, piY]

theorem addTensor_comm {α : Type} (F G : Tensor α) : addTensor F G = addTensor G F := by
  funext uv; simp [addTensor, add_comm]

theorem part4 (f : Series XY) :
    (IsGroupLikeShuffleDual (oneSeries, f) ↔ IsPrimShuffle f) ∧
      edsMapDual (oneSeries, f) = (oneSeries, piY f) ∧
      (IsGroupLikeStuffleDual (edsMapDual (oneSeries, f)) ↔ IsPrimStuffle (piY f)) := by
  refine ⟨?_, eds_eq f, ?_⟩
  · simp only [IsGroupLikeShuffleDual, IsPrimShuffle, pureDualTensor, Prod.mk.injEq, dShuffle_one,
      true_and]
    rw [addTensor_comm]
  · rw [eds_eq]
    simp only [IsGroupLikeStuffleDual, IsPrimStuffle, pureDualTensor, Prod.mk.injEq, dStuffle_one,
      true_and]
    rw [addTensor_comm]

theorem shuffle_y_rep (m : Nat) :
    shuffle [XY.y] (List.replicate m XY.y) = List.replicate (m + 1) (List.replicate (m + 1) XY.y) := by
  induction m with
  | zero => simp [shuffle]
  | succ m ih =>
    rw [List.replicate_succ, shuffle_cons_cons, ih]
    simp [shuffle, List.replicate_succ, List.map_replicate]

theorem encode_y1_rep (n : Nat) : encodeWord (List.replicate n y1) = List.replicate n XY.y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, encodeWord_cons, ih]; simp [y1, List.replicate_succ]

theorem part5a (f : Series XY) (hf : IsPrimShuffle f) (n : Nat) (hn : 2 ≤ n) :
    piYtilde f (List.replicate n y1) = 0 := by
  have h := congrFun hf ([XY.y], List.replicate (n - 1) XY.y)
  simp only [deltaShuffle, addTensor, pureTensor, sumRat_eq, shuffle_y_rep] at h
  rw [oneSeries_ne_nil _ (by simp; omega), oneSeries_ne_nil _ (by simp), mul_zero, zero_mul,
    add_zero, List.map_replicate, List.sum_replicate, show n - 1 + 1 = n by omega] at h
  simp only [piYtilde, encode_y1_rep]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hn'

theorem part5b (g : Series YIdx) (hg : IsPrimStuffle g) : g [y1, y1] = -(1 / 2 : ℚ) * g [y2] := by
  have h := congrFun hg ([y1], [y1])
  simp only [deltaStuffle, addTensor, pureTensor, sumRat_eq, stuffle, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, oneSeries_cons, mul_zero, zero_mul, add_zero, List.append_nil,
    List.cons_append, List.nil_append] at h
  have e : YIdx.add y1 y1 = y2 := rfl
  rw [e] at h
  linarith

theorem part5c (f : Series XY) (hf : IsPrimShuffle f) (hxy : f [XY.x, XY.y] ≠ 0) :
    ¬ IsPrimStuffle (piYtilde f) := by
  intro h
  have h1 := part5b _ h
  have h2 := part5a f hf 2 le_rfl
  have e1 : piYtilde f [y1, y1] = piYtilde f (List.replicate 2 y1) := rfl
  have e2 : piYtilde f [y2] = f [XY.x, XY.y] := rfl
  rw [e1, h2, e2] at h1
  apply hxy; linarith

theorem mulTensor_pure {α : Type} (a b c d : Series α) :
    mulTensor (pureTensor a b) (pureTensor c d) = pureTensor (mulSeries a c) (mulSeries b d) := by
  funext uv
  simp only [mulTensor, pureTensor, mulSeries, sumRat_eq]
  rw [← List.sum_map_mul_right]
  congr 1; apply List.map_congr_left; intro p _
  rw [← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro q _
  ring

theorem mulTensor_add_left {α : Type} (A B C : Tensor α) :
    mulTensor (addTensor A B) C = addTensor (mulTensor A C) (mulTensor B C) := by
  funext uv
  simp only [mulTensor, addTensor, sumRat_eq, add_mul, List.sum_map_add]

theorem mulTensor_add_right {α : Type} (A B C : Tensor α) :
    mulTensor A (addTensor B C) = addTensor (mulTensor A B) (mulTensor A C) := by
  funext uv
  simp only [mulTensor, addTensor, sumRat_eq, mul_add, List.sum_map_add]

theorem sum_map_sub' {β : Type} (l : List β) (f g : β → ℚ) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem dShuffle_sub (f g : Series XY) (uv : WordXY × WordXY) :
    deltaShuffle (subSeries f g) uv = deltaShuffle f uv - deltaShuffle g uv := by
  simp only [deltaShuffle, sumRat_eq]
  exact sum_map_sub' _ f g

theorem prim_sub (f g : Series XY) (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) :
    IsPrimShuffle (subSeries f g) := by
  funext uv
  rw [dShuffle_sub, hf, hg]
  simp only [addTensor, pureTensor, subSeries]; ring

theorem prim_mul_expand (f g : Series XY) (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) (uv : WordXY × WordXY) :
    deltaShuffle (mulSeries f g) uv = mulSeries f g uv.1 * oneSeries uv.2 + f uv.1 * g uv.2 +
      g uv.1 * f uv.2 + oneSeries uv.1 * mulSeries f g uv.2 := by
  rw [deltaShuffle_mul, hf, hg]
  simp only [mulTensor_add_left, mulTensor_add_right, mulTensor_pure, mul_one_s, one_mul_s]
  simp only [addTensor, pureTensor]; ring

theorem prim_bracket (f g : Series XY) (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) :
    IsPrimShuffle (bracketSeries f g) := by
  funext uv
  simp only [bracketSeries]
  rw [dShuffle_sub, prim_mul_expand f g hf hg, prim_mul_expand g f hg hf]
  simp only [addTensor, pureTensor, subSeries]; ring

theorem prim_f2 : IsPrimShuffle f2 := prim_bracket _ _ (dShuffle_gen _) (dShuffle_gen _)

theorem prim_f3 : IsPrimShuffle f3 :=
  prim_sub _ _ (prim_bracket _ _ (dShuffle_gen _) prim_f2) (prim_bracket _ _ (dShuffle_gen _) prim_f2)

def SuppLen {α : Type} (f : Series α) (n : Nat) : Prop := ∀ w, w.length ≠ n → f w = 0

theorem mem_splits {α : Type} : ∀ (w : List α) (p : List α × List α), p ∈ splits w → p.1 ++ p.2 = w
  | [], p, h => by simp [splits] at h; simp [h]
  | a :: w, p, h => by
    rw [splits_cons] at h
    simp only [List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · rfl
    · simp [mem_splits w q hq]

theorem supp_gen {α : Type} [DecidableEq α] (a : α) : SuppLen (genSeries a) 1 := by
  intro w hw; simp only [genSeries]; rw [if_neg]; rintro rfl; simp at hw

theorem supp_mul {α : Type} (f g : Series α) (a b : Nat) (hf : SuppLen f a) (hg : SuppLen g b) :
    SuppLen (mulSeries f g) (a + b) := by
  intro w hw
  simp only [mulSeries, sumRat_eq]
  apply sum_zero_of
  intro p hp
  have := congrArg List.length (mem_splits w p hp)
  rw [List.length_append] at this
  by_cases h : p.1.length = a
  · rw [hg p.2 (by omega), mul_zero]
  · rw [hf p.1 h, zero_mul]

theorem supp_sub {α : Type} (f g : Series α) (n : Nat) (hf : SuppLen f n) (hg : SuppLen g n) :
    SuppLen (subSeries f g) n := by
  intro w hw; simp [subSeries, hf w hw, hg w hw]

theorem supp_bracket {α : Type} (f g : Series α) (a b : Nat) (hf : SuppLen f a) (hg : SuppLen g b) :
    SuppLen (bracketSeries f g) (a + b) :=
  supp_sub _ _ _ (supp_mul _ _ _ _ hf hg) (by rw [add_comm]; exact supp_mul _ _ _ _ hg hf)

theorem supp_f2 : SuppLen f2 2 := supp_bracket _ _ 1 1 (supp_gen _) (supp_gen _)

theorem supp_f3 : SuppLen f3 3 :=
  supp_sub _ _ _ (supp_bracket _ _ 1 2 (supp_gen _) supp_f2) (supp_bracket _ _ 1 2 (supp_gen _) supp_f2)

def wt (w : WordY) : Nat := (w.map (fun g => g.pred + 1)).sum

theorem encode_length (w : WordY) : (encodeWord w).length = wt w := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [encodeWord_cons]; simp [wt, ih] at *; omega

theorem mem_stuffle_wt : ∀ (u v w : WordY), w ∈ stuffle u v → wt w = wt u + wt v
  | [], v, w, h => by simp [stuffle] at h; simp [h, wt]
  | a :: u, [], w, h => by simp [stuffle_nil_right] at h; simp [h, wt]
  | a :: u, b :: v, w, h => by
    rw [stuffle_cons_cons] at h
    simp only [List.mem_append, List.mem_map] at h
    rcases h with (⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩) | ⟨w', hw', rfl⟩
    · have := mem_stuffle_wt u (b :: v) w' hw'; simp only [wt, List.map_cons, List.sum_cons] at this ⊢; omega
    · have := mem_stuffle_wt (a :: u) v w' hw'; simp only [wt, List.map_cons, List.sum_cons] at this ⊢; omega
    · have := mem_stuffle_wt u v w' hw'; simp only [wt, List.map_cons, List.sum_cons, YIdx.add] at this ⊢; omega

theorem isY1_true (w : WordY) (h : isY1PowerGe2 w = true) : w = List.replicate w.length y1 := by
  simp only [isY1PowerGe2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact List.eq_replicate_iff.mpr ⟨rfl, h.2⟩

theorem wt_rep_y1 (n : Nat) : wt (List.replicate n y1) = n := by
  simp [wt, y1, List.sum_replicate]

theorem supp_piY (f : Series XY) (n : Nat) (hf : SuppLen f n) : ∀ w, wt w ≠ n → piY f w = 0 := by
  intro w hw
  simp only [piY, addSeries, piYtilde, corrTerm]
  rw [hf _ (by rw [encode_length]; exact hw), zero_add]
  split_ifs with h
  · rw [hf, zero_mul]
    have e := isY1_true w h
    rw [e, wt_rep_y1] at hw
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    simp only [isY1PowerGe2, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · rfl

theorem supp_piYtilde (f : Series XY) (n : Nat) (hf : SuppLen f n) : ∀ w, wt w ≠ n → piYtilde f w = 0 := by
  intro w hw
  simp only [piYtilde]
  exact hf _ (by rw [encode_length]; exact hw)

theorem wt_one (w : WordY) (h : wt w = 1) : w = [y1] := by
  rcases w with _ | ⟨⟨a⟩, w⟩
  · simp [wt] at h
  · rcases w with _ | ⟨⟨b⟩, w⟩
    · simp [wt] at h; simp [y1, h]
    · simp [wt] at h; omega

theorem wt_two (w : WordY) (h : wt w = 2) : w = [y2] ∨ w = [y1, y1] := by
  rcases w with _ | ⟨⟨a⟩, w⟩
  · simp [wt] at h
  · rcases w with _ | ⟨⟨b⟩, w⟩
    · simp [wt] at h; left; simp [y2, h]
    · rcases w with _ | ⟨⟨c⟩, w⟩
      · simp [wt] at h; right; simp [y1]; omega
      · simp [wt] at h; omega

theorem wt_pos (w : WordY) (h : w ≠ []) : 1 ≤ wt w := by
  rcases w with _ | ⟨a, w⟩
  · exact absurd rfl h
  · simp [wt]; omega

/- Criterion for stuffle primitivity of a series supported in weight `n`. -/
theorem primStuffle_of (g : Series YIdx) (n : Nat) (hg : ∀ w, wt w ≠ n → g w = 0) (h0 : g [] = 0)
    (hpair : ∀ u v : WordY, u ≠ [] → v ≠ [] → wt u + wt v = n →
      ((stuffle u v).map g).sum = 0) : IsPrimStuffle g := by
  funext ⟨u, v⟩
  simp only [deltaStuffle, addTensor, pureTensor, sumRat_eq]
  rcases u with _ | ⟨a, u⟩
  · simp [stuffle, oneSeries_nil, h0]
  rcases v with _ | ⟨b, v⟩
  · simp [stuffle_nil_right, oneSeries_nil, h0]
  rw [oneSeries_cons, oneSeries_cons, mul_zero, zero_mul, add_zero]
  by_cases hw : wt (a :: u) + wt (b :: v) = n
  · exact hpair _ _ (by simp) (by simp) hw
  · apply sum_zero_of
    intro w hmem
    exact hg w (by rw [mem_stuffle_wt _ _ _ hmem]; exact hw)

end OMA.S_mo_350906

namespace OMA.S_mo_350906

theorem v_f2 : f2 [XY.x, XY.y] = 1 := by
  simp [f2, bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries]

theorem v_f3a : f3 [XY.x, XY.x, XY.y] = 1 := by
  simp [f3, f2, bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries]

theorem v_f3b : f3 [XY.y, XY.x, XY.y] = -2 := by
  simp [f3, f2, bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries]; norm_num

theorem v_f3c : f3 [XY.x, XY.y, XY.y] = 1 := by
  simp [f3, f2, bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries]

theorem v_f3d : f3 [XY.y, XY.y, XY.y] = 0 := by
  simp [f3, f2, bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries]

theorem v_f2b : f2 [XY.y, XY.y] = 0 := by
  simp [f2, bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries]

end OMA.S_mo_350906

namespace OMA.S_mo_350906

theorem pY_11 (f : Series XY) : piY f [y1, y1] = f [XY.y, XY.y] + f [XY.x, XY.y] * (-1 / 2) := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y1]

theorem pY_2 (f : Series XY) : piY f [y2] = f [XY.x, XY.y] := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y2]

theorem pY_3 (f : Series XY) : piY f [⟨2⟩] = f [XY.x, XY.x, XY.y] := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen]

theorem pY_12 (f : Series XY) : piY f [y1, y2] = f [XY.y, XY.x, XY.y] := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y1, y2]

theorem pY_21 (f : Series XY) : piY f [y2, y1] = f [XY.x, XY.y, XY.y] := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y1, y2]

theorem pY_111 (f : Series XY) :
    piY f [y1, y1, y1] = f [XY.y, XY.y, XY.y] + f [XY.x, XY.x, XY.y] * (1 / 3) := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y1]

theorem piY_nil (f : Series XY) (n : Nat) (hn : n ≠ 0) (hf : SuppLen f n) : piY f [] = 0 :=
  supp_piY f n hf [] (by simp [wt]; omega)

theorem prim_piY_f2 : IsPrimStuffle (piY f2) := by
  refine primStuffle_of _ 2 (supp_piY f2 2 supp_f2) (piY_nil f2 2 (by decide) supp_f2) ?_
  intro u v hu hv h
  have h1 := wt_pos u hu
  have h2 := wt_pos v hv
  rw [wt_one u (by omega), wt_one v (by omega)]
  have e : stuffle [y1] [y1] = [[y1, y1], [y1, y1], [y2]] := by
    simp [stuffle, YIdx.add, y1, y2]
  rw [e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pY_11, pY_2, v_f2, v_f2b]
  norm_num

theorem prim_piY_f3 : IsPrimStuffle (piY f3) := by
  refine primStuffle_of _ 3 (supp_piY f3 3 supp_f3) (piY_nil f3 3 (by decide) supp_f3) ?_
  intro u v hu hv h
  have h1 := wt_pos u hu
  have h2 := wt_pos v hv
  have e11 : stuffle [y1] [y2] = [[y1, y2], [y2, y1], [⟨2⟩]] := by
    simp [stuffle, YIdx.add, y1, y2]
  have e12 : stuffle [y2] [y1] = [[y2, y1], [y1, y2], [⟨2⟩]] := by
    simp [stuffle, YIdx.add, y1, y2]
  have e13 : stuffle [y1] [y1, y1] =
      [[y1, y1, y1], [y1, y1, y1], [y1, y1, y1], [y1, y2], [y2, y1]] := by
    simp [stuffle, YIdx.add, y1, y2]
  have e14 : stuffle [y1, y1] [y1] =
      [[y1, y1, y1], [y1, y1, y1], [y1, y2], [y1, y1, y1], [y2, y1]] := by
    simp [stuffle, YIdx.add, y1, y2]
  have v3 : f3 [XY.x, XY.x, XY.y] = 1 := v_f3a
  by_cases hu1 : wt u = 1
  · rw [wt_one u hu1]
    rcases wt_two v (by omega) with rfl | rfl
    · rw [e11]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pY_3, pY_12, pY_21,
        v_f3a, v_f3b, v_f3c]
      norm_num
    · rw [e13]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pY_111, pY_12, pY_21,
        v_f3a, v_f3b, v_f3c, v_f3d]
      norm_num
  · rw [wt_one v (by omega)]
    rcases wt_two u (by omega) with rfl | rfl
    · rw [e12]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pY_3, pY_12, pY_21,
        v_f3a, v_f3b, v_f3c]
      norm_num
    · rw [e14]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pY_111, pY_12, pY_21,
        v_f3a, v_f3b, v_f3c, v_f3d]
      norm_num

theorem not_prim_f3 : ¬ IsPrimStuffle (piYtilde f3) := by
  intro h
  have := congrFun h ([y1], [y1, y1])
  have e13 : stuffle [y1] [y1, y1] =
      [[y1, y1, y1], [y1, y1, y1], [y1, y1, y1], [y1, y2], [y2, y1]] := by
    simp [stuffle, YIdx.add, y1, y2]
  simp only [deltaStuffle, addTensor, pureTensor, sumRat_eq, e13, oneSeries_cons, mul_zero,
    zero_mul, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  have a1 : piYtilde f3 [y1, y1, y1] = f3 [XY.y, XY.y, XY.y] := rfl
  have a2 : piYtilde f3 [y1, y2] = f3 [XY.y, XY.x, XY.y] := rfl
  have a3 : piYtilde f3 [y2, y1] = f3 [XY.x, XY.y, XY.y] := rfl
  rw [a1, a2, a3, v_f3b, v_f3c, v_f3d] at this
  norm_num at this

end OMA.S_mo_350906

theorem OMA.solution : type_of% @OMA.S_mo_350906.main := by
  refine ⟨⟨OMA.S_mo_350906.dShuffle_one, OMA.S_mo_350906.dShuffle_gen _, OMA.S_mo_350906.dShuffle_gen _,
      OMA.S_mo_350906.deltaShuffle_mul⟩,
    ⟨OMA.S_mo_350906.dStuffle_one, OMA.S_mo_350906.dStuffle_gen, OMA.S_mo_350906.deltaStuffle_mul⟩,
    OMA.S_mo_350906.part3, OMA.S_mo_350906.part4,
    ⟨OMA.S_mo_350906.part5a, OMA.S_mo_350906.part5b, OMA.S_mo_350906.part5c⟩,
    ⟨⟨OMA.S_mo_350906.prim_f2, OMA.S_mo_350906.part5c _ OMA.S_mo_350906.prim_f2
        (by rw [OMA.S_mo_350906.v_f2]; norm_num), OMA.S_mo_350906.prim_piY_f2⟩,
      ⟨OMA.S_mo_350906.prim_f3, OMA.S_mo_350906.not_prim_f3, OMA.S_mo_350906.prim_piY_f3⟩⟩⟩
