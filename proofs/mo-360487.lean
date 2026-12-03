import OMAStatements.S_mo_360487
import Mathlib

namespace OMA.W282

def VV (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => ({-1, 0, 1} : Finset ℤ))

theorem mem_VV {d : ℕ} {v : Fin d → ℤ} : v ∈ VV d ↔ ∀ i, v i ∈ ({-1, 0, 1} : Set ℤ) := by
  simp [VV, Fintype.mem_piFinset]

def pp {d : ℕ} (i : Fin d) : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ i.pos⟩

theorem pp_val {d : ℕ} (i : Fin d) : (pp i).val = if i.val + 1 < d then i.val + 1 else 0 := by
  unfold pp
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = d := by omega
    simp [this]

theorem pp_ne {d : ℕ} (hd : 2 ≤ d) (i : Fin d) : pp i ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [pp_val] at this
  split_ifs at this <;> omega

theorem pp_inj {d : ℕ} {i j : Fin d} (h : pp i = pp j) : i = j := by
  have := congrArg Fin.val h
  rw [pp_val, pp_val] at this
  apply Fin.ext
  split_ifs at this <;> omega

def Own {d : ℕ} (i : Fin d) (v : Fin d → ℤ) : Prop :=
  v ∈ VV d ∧ v i ≠ 0 ∧ (v = Pi.single i (v i) ∨ (v (pp i) = 0 ∧ ∀ j, j ≠ pp i → v j ≠ 0))

theorem own_unique {d : ℕ} (hd : 3 ≤ d) {i j : Fin d} {v : Fin d → ℤ}
    (hi : Own i v) (hj : Own j v) : i = j := by
  classical
  by_contra hij
  have key : ∀ (a b : Fin d), v = Pi.single a (v a) → (v (pp b) = 0 ∧ ∀ k, k ≠ pp b → v k ≠ 0) →
      False := by
    intro a b ha hb
    have hsub : (Finset.univ : Finset (Fin d)) ⊆ {a, pp b} := by
      intro k _
      by_cases hk : k = pp b
      · simp [hk]
      · have := hb.2 k hk
        by_cases hka : k = a
        · simp [hka]
        · exfalso; apply this; rw [ha]; simp [hka]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this
    have := this.trans (Finset.card_le_two)
    omega
  rcases hi with ⟨-, hi1, hi2 | hi2⟩ <;> rcases hj with ⟨-, hj1, hj2 | hj2⟩
  · apply hj1; rw [hi2]; simp [Ne.symm hij]
  · exact key i j hi2 hj2
  · exact key j i hj2 hi2
  · have : pp i = pp j := by
      by_contra hne
      exact hj2.2 (pp i) hne hi2.1
    exact hij (pp_inj this)

theorem card_Q {d : ℕ} (_i a b c : Fin d) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : ℤ) :
    (Fintype.piFinset (fun j : Fin d => if j = a then ({s} : Finset ℤ) else if j = b then {0}
      else if j = c then {1} else {1, -1})).card = 2 ^ (d - 3) := by
  classical
  rw [Fintype.card_piFinset]
  have : (fun j : Fin d => (if j = a then ({s} : Finset ℤ) else if j = b then {0}
      else if j = c then {1} else {1, -1}).card) =
      fun j => if j ∈ ({a, b, c} : Finset (Fin d)) then 1 else 2 := by
    funext j
    by_cases h1 : j = a
    · simp [h1]
    · by_cases h2 : j = b
      · subst h2; simp [Ne.symm hab]
      · by_cases h3 : j = c
        · subst h3; simp [Ne.symm hac, Ne.symm hbc]
        · simp [h1, h2, h3]
  rw [this, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff,
    Finset.card_univ, Fintype.card_fin]
  have : ({a, b, c} : Finset (Fin d)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  simp [this]

theorem coord {d : ℕ} (hd : 3 ≤ d) (i : Fin d) (t : ℤ) (ht : |t| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ)) :
    ∃ T : Finset (Fin d → ℤ), (∀ v ∈ T, Own i v) ∧ ∑ v ∈ T, v = Pi.single i t := by
  classical
  by_cases ht0 : t = 0
  · exact ⟨∅, by simp, by simp [ht0]⟩
  obtain ⟨s, hs, hst⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ t = s * (t.natAbs : ℤ) := by
    rcases lt_or_gt_of_ne ht0 with h | h
    · exact ⟨-1, Or.inr rfl, by omega⟩
    · exact ⟨1, Or.inl rfl, by omega⟩
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsVV : s ∈ ({-1, 0, 1} : Set ℤ) := by rcases hs with rfl | rfl <;> simp
  obtain ⟨c, hci, hcp⟩ : ∃ c : Fin d, c ≠ i ∧ c ≠ pp i := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have hsub : (Finset.univ : Finset (Fin d)) ⊆ {i, pp i} := by
      intro k _
      by_cases hk : k = i
      · simp [hk]
      · simp [hne k hk]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this
    have := this.trans (Finset.card_le_two)
    omega
  have hpi : pp i ≠ i := pp_ne (by omega) i
  set k := t.natAbs with hk
  have hkb : k ≤ 2 ^ (d - 2) + 1 := by
    have : (k : ℤ) ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ) := by rw [hk, Int.natCast_natAbs]; exact ht
    exact_mod_cast this
  have hpow : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
    rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]; ring
  set Q := Fintype.piFinset (fun j : Fin d => if j = i then ({s} : Finset ℤ) else if j = pp i then {0}
      else if j = c then {1} else {1, -1}) with hQ
  have hQc : Q.card = 2 ^ (d - 3) := card_Q i i (pp i) c hpi.symm hci.symm hcp.symm s
  obtain ⟨C, hCQ, hCc⟩ := Finset.exists_subset_card_eq (s := Q) (n := k / 2) (by omega)
  have memQ : ∀ w ∈ Q, w i = s ∧ w (pp i) = 0 ∧ w c = 1 ∧ ∀ j, j ≠ i → j ≠ pp i → (w j = 1 ∨ w j = -1) := by
    intro w hw
    rw [hQ, Fintype.mem_piFinset] at hw
    refine ⟨by simpa using hw i, by simpa [hpi] using hw (pp i), by simpa [hci, hcp] using hw c, ?_⟩
    intro j h1 h2
    have := hw j
    by_cases h3 : j = c
    · subst h3; simp [h1, h2] at this; simp [this]
    · simpa [h1, h2, h3] using this
  let R : (Fin d → ℤ) → (Fin d → ℤ) := fun w j => if j = i then w j else -w j
  have hRinj : Function.Injective R := by
    intro a b h
    funext j
    have := congrFun h j
    simp only [R] at this
    split_ifs at this <;> linarith
  let E : Finset (Fin d → ℤ) := if k % 2 = 1 then {Pi.single i s} else ∅
  refine ⟨C ∪ C.image R ∪ E, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_image] at hv
    rcases hv with (hv | ⟨w, hw, rfl⟩) | hv
    · obtain ⟨h1, h2, h3, h4⟩ := memQ v (hCQ hv)
      refine ⟨mem_VV.mpr fun j => ?_, by rw [h1]; exact hs0, Or.inr ⟨h2, fun j hj => ?_⟩⟩
      · by_cases hj1 : j = i
        · rw [hj1, h1]; exact hsVV
        · by_cases hj2 : j = pp i
          · rw [hj2, h2]; simp
          · rcases h4 j hj1 hj2 with h | h <;> simp [h]
      · by_cases hj1 : j = i
        · rw [hj1, h1]; exact hs0
        · rcases h4 j hj1 hj with h | h <;> simp [h]
    · obtain ⟨h1, h2, h3, h4⟩ := memQ w (hCQ hw)
      refine ⟨mem_VV.mpr fun j => ?_, by simp [R, h1, hs0], Or.inr ⟨by simp [R, hpi, h2], fun j hj => ?_⟩⟩
      · by_cases hj1 : j = i
        · simp only [R, hj1, if_true, h1]; exact hsVV
        · by_cases hj2 : j = pp i
          · simp [R, hj2, hpi, h2]
          · rcases h4 j hj1 hj2 with h | h <;> simp [R, hj1, h]
      · by_cases hj1 : j = i
        · simp [R, hj1, h1, hs0]
        · rcases h4 j hj1 hj with h | h <;> simp [R, hj1, h]
    · simp only [E] at hv
      split_ifs at hv
      · rw [Finset.mem_singleton] at hv
        subst hv
        refine ⟨mem_VV.mpr fun j => ?_, by simp [hs0], Or.inl (by simp)⟩
        by_cases hj1 : j = i
        · subst hj1; simpa using hsVV
        · simp [hj1]
      · simp at hv
  · have hd1 : Disjoint C (C.image R) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_image] at hb
      obtain ⟨w, hw, hwa⟩ := hb
      have h1 := (memQ a (hCQ ha)).2.2.1
      have h2 := (memQ w (hCQ hw)).2.2.1
      rw [← hwa] at h1
      simp [R, hci, h2] at h1
    have hd2 : Disjoint (C ∪ C.image R) E := by
      simp only [E]
      split_ifs
      · rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_image]
        rintro (h | ⟨w, hw, hwa⟩)
        · have := (memQ _ (hCQ h)).2.2.1
          simp [hci] at this
        · have h2 := (memQ w (hCQ hw)).2.2.1
          have := congrFun hwa c
          simp [R, hci, h2] at this
      · exact Finset.disjoint_empty_right _
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_image (fun a _ b _ h => hRinj h),
      ← Finset.sum_add_distrib]
    have hpair : ∀ w ∈ C, w + R w = Pi.single i (2 * s) := by
      intro w hw
      have h1 := (memQ w (hCQ hw)).1
      funext j
      by_cases hj : j = i
      · subst hj; simp [R, h1]; ring
      · simp [R, hj]
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, hCc]
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [E]
      have hk2 := Nat.div_add_mod k 2
      split_ifs with hodd
      · simp [hst]
        have h' : (k : ℤ) / 2 * 2 + 1 = k := by omega
        linear_combination s * h'
      · simp [hst]
        have h' : (k : ℤ) / 2 * 2 = k := by omega
        linear_combination s * h'
    · simp only [E]
      split_ifs <;> simp [hj]

theorem d2check : ∀ a b : Fin 5, ∃ S ∈ (VV 2).powerset,
    (∑ v ∈ S, v) 0 = (a : ℤ) - 2 ∧ (∑ v ∈ S, v) 1 = (b : ℤ) - 2 := by
  decide +kernel

theorem part1 (d : ℕ) (hd : 2 ≤ d) : ∀ z : Fin d → ℤ,
    (∀ i : Fin d, |z i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ)) → z ∈ OMA.S_mo_360487.subsetSums d := by
  classical
  intro z hz
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · obtain rfl : d = 2 := by omega
    have h0 := abs_le.mp (hz 0)
    have h1 := abs_le.mp (hz 1)
    norm_num at h0 h1
    obtain ⟨S, hS, e0, e1⟩ := d2check ⟨(z 0 + 2).toNat, by omega⟩ ⟨(z 1 + 2).toNat, by omega⟩
    refine ⟨S, fun v hv => mem_VV.mp (Finset.mem_powerset.mp hS hv), ?_⟩
    funext j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue] at e0 ⊢; rw [e0]; omega
    · simp only [Fin.mk_one, Fin.isValue] at e1 ⊢; rw [e1]; omega
  · choose T hT hsum using fun i => coord h3 i (z i) (hz i)
    refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨i, -, hi⟩ := hv
      exact mem_VV.mp (hT i v hi).1
    · rw [Finset.sum_biUnion]
      · simp_rw [hsum]
        exact (Finset.univ_sum_single z).symm
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro v hvi hvj
        exact hij (own_unique h3 (hT i v hvi) (hT j v hvj))

end OMA.W282

namespace OMA.W282

theorem n2_eq {d : ℕ} (x : Fin d → ℝ) :
    OMA.S_mo_360487.norm2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [OMA.S_mo_360487.norm2, Real.norm_eq_abs, sq_abs]

theorem geo {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (hX : ‖X‖ = 1) (hW : W ≠ 0) (M r : ℝ)
    (hM : 0 < M) (h : ‖M • X - W‖ ≤ r) : ‖X - ‖W‖⁻¹ • W‖ ≤ 2 * r / M := by
  have hWn : 0 < ‖W‖ := norm_pos_iff.mpr hW
  set a := M⁻¹ with ha
  have ha0 : 0 < a := inv_pos.mpr hM
  have e1 : X - a • W = a • (M • X - W) := by
    rw [smul_sub, smul_smul, ha, inv_mul_cancel₀ hM.ne', one_smul]
  have h1 : ‖X - a • W‖ ≤ a * r := by
    rw [e1, norm_smul, Real.norm_of_nonneg ha0.le]
    exact mul_le_mul_of_nonneg_left h ha0.le
  have h2 : ‖a • W - ‖W‖⁻¹ • W‖ ≤ ‖X - a • W‖ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have : |a - ‖W‖⁻¹| * ‖W‖ = |‖a • W‖ - ‖X‖| := by
      rw [norm_smul, Real.norm_of_nonneg ha0.le, hX, ← abs_of_pos hWn, ← abs_mul, abs_of_pos hWn]
      congr 1
      field_simp
    rw [this, norm_sub_rev X]
    exact abs_norm_sub_norm_le _ _
  calc ‖X - ‖W‖⁻¹ • W‖ = ‖(X - a • W) + (a • W - ‖W‖⁻¹ • W)‖ := by congr 1; abel
    _ ≤ ‖X - a • W‖ + ‖a • W - ‖W‖⁻¹ • W‖ := norm_add_le _ _
    _ ≤ 2 * (a * r) := by linarith
    _ = 2 * r / M := by rw [ha]; field_simp

theorem geo2 {d : ℕ} (x w : Fin d → ℝ) (hx : OMA.S_mo_360487.norm2 x = 1) (hw : w ≠ 0) (M r : ℝ)
    (hM : 0 < M) (h : OMA.S_mo_360487.norm2 (M • x - w) ≤ r) :
    OMA.S_mo_360487.norm2 (x - fun i => w i / OMA.S_mo_360487.norm2 w) ≤ 2 * r / M := by
  have e : (fun i => w i / OMA.S_mo_360487.norm2 w) = (OMA.S_mo_360487.norm2 w)⁻¹ • w := by
    funext i; simp [div_eq_inv_mul]
  rw [e]
  have hnw : OMA.S_mo_360487.norm2 w = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := n2_eq w
  rw [n2_eq, WithLp.toLp_sub, WithLp.toLp_smul, hnw]
  rw [n2_eq] at hx h
  rw [WithLp.toLp_sub, WithLp.toLp_smul] at h
  have hW : (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h0; apply hw; exact (WithLp.toLp_eq_zero 2).mp h0
  exact geo _ _ hx hW M r hM h

theorem approx {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℝ) (hx : OMA.S_mo_360487.norm2 x = 1) :
    ∃ w : Fin d → ℤ, (∀ i, |w i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ)) ∧ w ≠ 0 ∧
      OMA.S_mo_360487.norm2 ((((2 ^ (d - 2) + 1 : ℕ) : ℝ)) • x - fun i => (w i : ℝ)) ≤
        Real.sqrt d / 2 := by
  set Mn : ℕ := 2 ^ (d - 2) + 1 with hMn
  have hdM : d ≤ Mn := by have := Nat.lt_two_pow_self (n := d - 2); omega
  have hM2 : 2 ≤ Mn := by have := Nat.one_le_two_pow (n := d - 2); omega
  have hsum : ∑ i, x i ^ 2 = 1 := by
    have h0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have := hx
    unfold OMA.S_mo_360487.norm2 at this
    rw [Real.sqrt_eq_one] at this
    exact this
  have hxi : ∀ i, |x i| ≤ 1 := by
    intro i
    have : x i ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [abs_le]; constructor <;> nlinarith
  set M : ℝ := (Mn : ℝ) with hM
  have hMpos : (2 : ℝ) ≤ M := by rw [hM]; exact_mod_cast hM2
  refine ⟨fun i => round (M * x i), ?_, ?_, ?_⟩
  · intro i
    have h1 := abs_sub_round (M * x i)
    have h2 : |M * x i| ≤ M := by
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith [hxi i, abs_nonneg (x i)]
    have h3 : |((round (M * x i) : ℤ) : ℝ)| < (Mn : ℝ) + 1 := by
      rw [abs_lt]; rw [abs_le] at h1 h2; constructor <;> linarith
    have h4 : |round (M * x i)| < (Mn : ℤ) + 1 := by
      have := h3; rw [← Int.cast_abs] at this; exact_mod_cast this
    show |round (M * x i)| ≤ ((Mn : ℕ) : ℤ)
    omega
  · intro h0
    have hr : ∀ i, |M * x i| ≤ 1 / 2 := by
      intro i
      have h1 := abs_sub_round (M * x i)
      have := congrFun h0 i
      simp only [Pi.zero_apply] at this
      rw [this] at h1
      simpa using h1
    have : ∑ i, (M * x i) ^ 2 ≤ ∑ _i : Fin d, (1 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have := abs_le.mp (hr i)
      nlinarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
    have e : ∑ i, (M * x i) ^ 2 = M ^ 2 := by
      simp_rw [mul_pow]; rw [← Finset.mul_sum, hsum, mul_one]
    rw [e] at this
    have hdM' : (d : ℝ) ≤ M := by rw [hM]; exact_mod_cast hdM
    simp at this
    nlinarith
  · unfold OMA.S_mo_360487.norm2
    have : ∑ i, ((M • x - fun i => ((round (M * x i) : ℤ) : ℝ)) i) ^ 2 ≤ (d : ℝ) / 4 := by
      have : ∑ i, ((M • x - fun i => ((round (M * x i) : ℤ) : ℝ)) i) ^ 2 ≤ ∑ _i : Fin d, (1 / 4 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have := abs_le.mp (abs_sub_round (M * x i))
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      simpa [div_eq_mul_inv, mul_comm] using this
    calc Real.sqrt _ ≤ Real.sqrt ((d : ℝ) / 4) := Real.sqrt_le_sqrt this
      _ = Real.sqrt d / 2 := by
        rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
        congr 1
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end OMA.W282

namespace OMA.W282

theorem n2_pos {d : ℕ} (v : Fin d → ℝ) (hv : v ≠ 0) : 0 < OMA.S_mo_360487.norm2 v := by
  rw [n2_eq, norm_pos_iff]
  intro h0; apply hv; exact (WithLp.toLp_eq_zero 2).mp h0

theorem n2_tri {d : ℕ} (a b : Fin d → ℝ) :
    OMA.S_mo_360487.norm2 (a - b) ≤ OMA.S_mo_360487.norm2 a + OMA.S_mo_360487.norm2 b := by
  rw [n2_eq, n2_eq a, n2_eq b, WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem n2_single {d : ℕ} (j : Fin d) (c : ℝ) : OMA.S_mo_360487.norm2 (Pi.single j c) = |c| := by
  unfold OMA.S_mo_360487.norm2
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp [Real.sqrt_sq_eq_abs]

theorem castne {d : ℕ} (w : Fin d → ℤ) (hw : w ≠ 0) : (fun i => (w i : ℝ)) ≠ 0 := by
  intro h; apply hw; funext i; have := congrFun h i; simpa using this

theorem part2 (d : ℕ) (hd : 2 ≤ d) : ∀ x : Fin d → ℝ, OMA.S_mo_360487.norm2 x = 1 →
    ∃ u ∈ OMA.S_mo_360487.Vsum d,
      OMA.S_mo_360487.norm2 (x - u) ≤ Real.sqrt (d : ℝ) / ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  intro x hx
  obtain ⟨w, hbox, hw0, hnear⟩ := approx hd x hx
  have hM : (0 : ℝ) < ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by positivity
  refine ⟨_, ⟨w, part1 d hd w hbox, hw0, fun i => rfl⟩, ?_⟩
  have := geo2 x _ hx (castne w hw0) _ _ hM hnear
  calc _ ≤ _ := this
    _ = _ := by ring

theorem part3 (d : ℕ) (hd : 2 ≤ d) : ∀ u ∈ OMA.S_mo_360487.Vsum d,
    ∃ u' ∈ OMA.S_mo_360487.Vsum d, u' ≠ u ∧
      OMA.S_mo_360487.norm2 (u - u') ≤ 3 * Real.sqrt (d : ℝ) / ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  classical
  rintro u ⟨z, hz, hz0, hu⟩
  have hM2 : 2 ≤ 2 ^ (d - 2) + 1 := by have := Nat.one_le_two_pow (n := d - 2); omega
  have hM : (0 : ℝ) < ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by positivity
  have hsq : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ d)
  have hu1 : OMA.S_mo_360487.norm2 u = 1 := by
    have hzpos := n2_pos _ (castne z hz0)
    have e : u = (OMA.S_mo_360487.norm2 (fun j => (z j : ℝ)))⁻¹ • (fun j => (z j : ℝ)) := by
      funext i; rw [hu i]; simp [div_eq_inv_mul]
    rw [e, n2_eq, WithLp.toLp_smul, norm_smul, ← n2_eq, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hzpos.ne']
  obtain ⟨w, hbox, hw0, hnear⟩ := approx hd u hu1
  by_cases hne : (fun i => (w i : ℝ) / OMA.S_mo_360487.norm2 (fun j => (w j : ℝ))) = u
  · -- perturb w
    obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
      by_contra hcon; simp only [not_exists, not_not] at hcon; exact hw0 (funext hcon)
    obtain ⟨j, hjk⟩ : ∃ j : Fin d, j ≠ k := by
      by_cases h0 : k.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    set δ : ℤ := if 0 < w j then -1 else 1 with hδ
    have hδ0 : δ ≠ 0 := by rw [hδ]; split_ifs <;> norm_num
    have hδ1 : |(δ : ℝ)| = 1 := by rw [hδ]; split_ifs <;> norm_num
    set w' : Fin d → ℤ := w + Pi.single j δ with hw'
    have hw'k : w' k = w k := by simp [hw', hjk.symm]
    have hw'0 : w' ≠ 0 := fun h => hk (by rw [← hw'k, h]; rfl)
    have hbox' : ∀ i, |w' i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ) := by
      intro i
      by_cases hij : i = j
      · subst hij
        have hb := abs_le.mp (hbox i)
        have hM2' : (2 : ℤ) ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ) := by exact_mod_cast hM2
        generalize ((2 ^ (d - 2) + 1 : ℕ) : ℤ) = m at hb hM2' ⊢
        simp only [hw', Pi.add_apply, Pi.single_eq_same, hδ]
        rw [abs_le]
        split_ifs with hpos <;> constructor <;> omega
      · simpa [hw', hij] using hbox i
    have hcast : (fun i => (w' i : ℝ)) = (fun i => (w i : ℝ)) + Pi.single j (δ : ℝ) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [hw']
      · simp [hw', hij]
    have hnear' : OMA.S_mo_360487.norm2 ((((2 ^ (d - 2) + 1 : ℕ) : ℝ)) • u - fun i => (w' i : ℝ)) ≤
        Real.sqrt d / 2 + 1 := by
      rw [hcast, ← sub_sub]
      calc _ ≤ _ := n2_tri _ _
        _ ≤ _ := by rw [n2_single, hδ1]; linarith
    refine ⟨_, ⟨w', part1 d hd w' hbox', hw'0, fun i => rfl⟩, ?_, ?_⟩
    · intro heq
      rw [← hne] at heq
      have hN := n2_pos _ (castne w hw0)
      have hN' := n2_pos _ (castne w' hw'0)
      have ek := congrFun heq k
      simp only [hw'k] at ek
      have hwk : (w k : ℝ) ≠ 0 := by exact_mod_cast hk
      have eN : OMA.S_mo_360487.norm2 (fun i => (w' i : ℝ)) =
          OMA.S_mo_360487.norm2 (fun i => (w i : ℝ)) := by
        rw [div_eq_div_iff hN'.ne' hN.ne'] at ek
        exact (mul_left_cancel₀ hwk ek).symm
      have ej := congrFun heq j
      simp only [eN] at ej
      rw [div_left_inj' hN.ne'] at ej
      have : w' j = w j := by exact_mod_cast ej
      simp [hw'] at this
      exact hδ0 this
    · have := geo2 u _ hu1 (castne w' hw'0) _ _ hM hnear'
      calc _ ≤ _ := this
        _ ≤ _ := by
          rw [div_le_div_iff_of_pos_right hM]
          linarith
  · refine ⟨_, ⟨w, part1 d hd w hbox, hw0, fun i => rfl⟩, hne, ?_⟩
    have := geo2 u _ hu1 (castne w hw0) _ _ hM hnear
    calc _ ≤ _ := this
      _ ≤ _ := by
        rw [div_le_div_iff_of_pos_right hM]
        have := Real.sqrt_nonneg (d : ℝ)
        linarith

end OMA.W282

namespace OMA.W282

theorem prodcard {d : ℕ} (i : Fin d) (a : ℤ) :
    ∏ j, (Function.update (fun _ : Fin d => ({-1, 0, 1} : Finset ℤ)) i {a} j).card = 3 ^ (d - 1) := by
  classical
  have : (fun j => (Function.update (fun _ : Fin d => ({-1, 0, 1} : Finset ℤ)) i {a} j).card)
      = Function.update (fun _ : Fin d => 3) i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; decide
  rw [this, Finset.prod_update_of_mem (Finset.mem_univ i), one_mul, Finset.prod_const,
    Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
  simp

theorem card_fix {d : ℕ} (i : Fin d) (a : ℤ) :
    ((VV d).filter (fun v => v i = a)).card ≤ 3 ^ (d - 1) := by
  classical
  have hsub : (VV d).filter (fun v => v i = a) ⊆
      Fintype.piFinset (Function.update (fun _ : Fin d => ({-1, 0, 1} : Finset ℤ)) i {a}) := by
    intro v hv
    simp only [Finset.mem_filter, VV, Fintype.mem_piFinset] at hv
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst hj; simp [hv.2]
    · rw [Function.update_of_ne hj]; exact hv.1 j
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, prodcard]

theorem part4 (d : ℕ) : ∀ z ∈ OMA.S_mo_360487.subsetSums d, ∀ i : Fin d,
    |z i| ≤ ((3 ^ (d - 1) : ℕ) : ℤ) := by
  classical
  rintro z ⟨S, hS, rfl⟩ i
  have hSV : S ⊆ VV d := fun v hv => mem_VV.mpr (hS v hv)
  rw [Finset.sum_apply]
  have hup : ∑ v ∈ S, v i ≤ ((S.filter (fun v => v i = 1)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro v hv
    have := hS v hv i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h <;> simp [h]
  have hlo : -((S.filter (fun v => v i = -1)).card : ℤ) ≤ ∑ v ∈ S, v i := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro v hv
    have := hS v hv i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h <;> simp [h]
  have c1 : (S.filter (fun v => v i = 1)).card ≤ 3 ^ (d - 1) :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hSV)).trans (card_fix i 1)
  have c2 : (S.filter (fun v => v i = -1)).card ≤ 3 ^ (d - 1) :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hSV)).trans (card_fix i (-1))
  rw [abs_le]
  constructor
  · have : ((S.filter (fun v => v i = -1)).card : ℤ) ≤ ((3 ^ (d - 1) : ℕ) : ℤ) := by exact_mod_cast c2
    linarith
  · have : ((S.filter (fun v => v i = 1)).card : ℤ) ≤ ((3 ^ (d - 1) : ℕ) : ℤ) := by exact_mod_cast c1
    linarith

theorem part5 (d : ℕ) (hd : 2 ≤ d) : ∃ z ∈ OMA.S_mo_360487.subsetSums d, ∃ i : Fin d,
    z i = ((3 ^ (d - 1) : ℕ) : ℤ) := by
  classical
  let i : Fin d := ⟨0, by omega⟩
  let T := Fintype.piFinset (Function.update (fun _ : Fin d => ({-1, 0, 1} : Finset ℤ)) i {1})
  refine ⟨∑ v ∈ T, v, ⟨T, ?_, rfl⟩, i, ?_⟩
  · intro v hv j
    rw [Fintype.mem_piFinset] at hv
    have := hv j
    by_cases hj : j = i
    · subst hj; simp at this; simp [this]
    · rw [Function.update_of_ne hj] at this; simpa using this
  · rw [Finset.sum_apply]
    have : ∀ v ∈ T, v i = 1 := by
      intro v hv
      rw [Fintype.mem_piFinset] at hv
      simpa using hv i
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Fintype.card_piFinset, prodcard]

end OMA.W282

theorem OMA.solution : type_of% @OMA.S_mo_360487.main := by
  intro d hd
  exact ⟨OMA.W282.part1 d hd, OMA.W282.part2 d hd, OMA.W282.part3 d hd, OMA.W282.part4 d,
    OMA.W282.part5 d hd⟩
