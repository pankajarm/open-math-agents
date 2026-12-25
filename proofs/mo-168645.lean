import OMAStatements.S_mo_168645
import Mathlib

namespace OMA_H_S
open OMA.S_mo_168645 Matrix

abbrev G := GL (Fin 2) ℤ_[2]

lemma dvd_iff (n : ℕ) (x y : ℤ_[2]) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ (2:ℤ_[2])^n ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  norm_num

lemma red_iff (n : ℕ) (a b : G) :
    redPow n a = redPow n b ↔ ∀ i j, (2:ℤ_[2])^n ∣ a.val i j - b.val i j := by
  constructor
  · intro h i j
    rw [← dvd_iff]
    have := congrArg (fun u : GL (Fin 2) (ZMod (2^n)) => u.val i j) h
    exact this
  · intro h
    apply Units.ext
    ext i j
    exact (dvd_iff n _ _).2 (h i j)

lemma mem_iff (n : ℕ) (a : G) :
    a ∈ Gamma n ↔ ∀ i j, (2:ℤ_[2])^n ∣ a.val i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j := by
  have := red_iff n a 1
  rw [map_one] at this
  exact this

lemma unit_of (d : ℤ_[2]) (h : (2:ℤ_[2]) ∣ d - 1) : IsUnit d := by
  obtain ⟨c, hc⟩ := h
  have : ‖-(2 * c)‖ < 1 := by
    rw [norm_neg, norm_mul]
    have h2 : ‖(2:ℤ_[2])‖ = (2:ℝ)⁻¹ := by
      have := PadicInt.norm_p (p := 2)
      simpa using this
    rw [h2]
    have := PadicInt.norm_le_one c
    linarith
  have hu := isUnit_one_sub_of_norm_lt_one this
  have e : d = 1 - -(2 * c) := by linear_combination hc
  rw [e]; exact hu

lemma mk_unit (n : ℕ) (hn : 1 ≤ n) (X : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    ∃ g : G, g.val = 1 + (2:ℤ_[2])^n • X := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have : IsUnit (1 + (2:ℤ_[2])^(m+1) • X).det := by
    apply unit_of
    refine ⟨2^m * (X 0 0 + X 1 1) + 2^(2*m+1) * (X 0 0 * X 1 1 - X 0 1 * X 1 0), ?_⟩
    simp [Matrix.det_fin_two]
    ring
  obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).2 this
  exact ⟨g, hg⟩

lemma decomp (n : ℕ) (g : G) (h : g ∈ Gamma n) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℤ_[2], g.val = 1 + (2:ℤ_[2])^n • X := by
  rw [mem_iff] at h
  choose X hX using h
  refine ⟨Matrix.of X, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  linear_combination hX i j

lemma lift (H : Subgroup G)
    (h3 : ∀ g ∈ Gamma 1, ∃ h ∈ H, redPow 3 h = redPow 3 g) :
    ∀ m, ∀ g ∈ Gamma (m+2), ∃ h ∈ H, redPow (m+3) h = redPow (m+3) g := by
  intro m
  induction m with
  | zero =>
    intro g hg
    apply h3
    rw [mem_iff] at hg ⊢
    intro i j
    exact dvd_trans (pow_dvd_pow 2 (by omega)) (hg i j)
  | succ m ih =>
    intro g hg
    obtain ⟨X, hX⟩ := decomp _ g hg
    obtain ⟨g', hg'⟩ := mk_unit (m+2) (by omega) X
    have hm : g' ∈ Gamma (m+2) := by
      rw [mem_iff]; intro i j
      refine ⟨X i j, ?_⟩
      rw [hg']; simp
    obtain ⟨h, hH, he⟩ := ih g' hm
    refine ⟨h^2, H.pow_mem hH 2, ?_⟩
    rw [red_iff] at he
    choose Z hZ using he
    have hh : h.val = 1 + (2:ℤ_[2])^(m+2) • (X + (2:ℤ_[2]) • Matrix.of Z) := by
      ext i j
      have := hZ i j
      rw [hg'] at this
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
      linear_combination this
    have key : (h^2 : G).val = g.val + (2:ℤ_[2])^(m+1+3) •
        (Matrix.of Z + (2:ℤ_[2])^m • ((X + (2:ℤ_[2]) • Matrix.of Z) * (X + (2:ℤ_[2]) • Matrix.of Z))) := by
      rw [Units.val_pow_eq_pow_val, hh, hX]
      generalize hW : X + (2:ℤ_[2]) • Matrix.of Z = W
      have e1 : (1 + (2:ℤ_[2])^(m+2) • W)^2 = 1 + (2:ℤ_[2])^(m+3) • W + (2:ℤ_[2])^(2*m+4) • (W * W) := by
        rw [sq, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, ← pow_add]
        rw [show m+2+(m+2) = 2*m+4 by ring, show m+3 = (m+2)+1 by ring, pow_succ (2:ℤ_[2]) (m+2), mul_two, add_smul]
        abel
      rw [e1, ← hW]
      generalize (X + (2:ℤ_[2]) • Matrix.of Z) * (X + (2:ℤ_[2]) • Matrix.of Z) = V
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [red_iff]
    intro i j
    rw [key, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

lemma all (H : Subgroup G)
    (h3 : ∀ g ∈ Gamma 1, ∃ h ∈ H, redPow 3 h = redPow 3 g) (g : G) (hg : g ∈ Gamma 1) :
    ∀ m, ∃ h ∈ H, redPow (m+3) h = redPow (m+3) g := by
  intro m
  induction m with
  | zero => exact h3 g hg
  | succ m ih =>
    obtain ⟨h, hH, he⟩ := ih
    have hm : h⁻¹ * g ∈ Gamma (m+3) := by
      change redPow (m+3) (h⁻¹ * g) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    obtain ⟨k, kH, ke⟩ := lift H h3 (m+1) _ hm
    refine ⟨h * k, H.mul_mem hH kH, ?_⟩
    change redPow (m+1+3) (h*k) = redPow (m+1+3) g
    rw [map_mul, ke, ← map_mul, mul_inv_cancel_left]

lemma tend (a : ℕ → G) (g : G) (ha : ∀ m, redPow (m+3) (a m) = redPow (m+3) g) :
    Filter.Tendsto (fun m => (a m).val) Filter.atTop (nhds g.val) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun m => ((2:ℝ)⁻¹)^m) (fun m => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h := (red_iff _ _ _).1 (ha m) i j
  have h' : (2:ℤ_[2])^m ∣ (a m).val i j - g.val i j := dvd_trans (pow_dvd_pow 2 (by omega)) h
  rw [← Ideal.mem_span_singleton] at h'
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) ((a m).val i j - g.val i j) m).2 (by simpa using h')
  simpa [_root_.zpow_neg, inv_pow] using this

lemma open3 : IsOpen (Gamma 3 : Set G) := by
  have e : (Gamma 3 : Set G) = ⋂ i, ⋂ j, (fun g : G => g.val i j) ⁻¹'
      Metric.closedBall ((1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j) ((2:ℝ)^(-(3:ℕ):ℤ)) := by
    ext g
    simp only [SetLike.mem_coe, mem_iff, Set.mem_iInter, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [← Ideal.mem_span_singleton]
    have := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (g.val i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j) 3
    simpa using this.symm
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  refine (IsUltrametricDist.isOpen_closedBall _ (by positivity)).preimage ?_
  exact (Units.continuous_val).matrix_elem i j

end OMA_H_S

open OMA.S_mo_168645 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_168645.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have surj : Function.Surjective (redPow 1) := by
      intro M
      have : ∀ i j, ∃ x : ℤ_[2], PadicInt.toZModPow 1 x = M.val i j := fun i j =>
        ⟨((M.val i j).val : ℤ_[2]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
      choose L hL using this
      have hm : (PadicInt.toZModPow 1).mapMatrix (Matrix.of L) = M.val := by
        ext i j; exact hL i j
      have hd : PadicInt.toZModPow 1 (Matrix.of L).det = M.val.det := by
        rw [RingHom.map_det, hm]
      have hu : IsUnit (Matrix.of L).det := by
        by_contra h
        have h1 : ‖(Matrix.of L).det‖ < 1 := PadicInt.mem_nonunits.1 h
        rw [PadicInt.norm_lt_one_iff_dvd] at h1
        have h2 : PadicInt.toZModPow 1 (Matrix.of L).det = PadicInt.toZModPow 1 0 := by
          rw [dvd_iff]; simpa using h1
        rw [hd, map_zero] at h2
        have h3 := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
        rw [h2] at h3
        have : Fact (1 < 2^1) := ⟨by norm_num⟩
        exact not_isUnit_zero h3
      obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hu
      refine ⟨g, Units.ext ?_⟩
      change (PadicInt.toZModPow 1).mapMatrix g.val = M.val
      rw [hg, hm]
    unfold Gamma
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 surj, Subgroup.card_top, Nat.card_eq_fintype_card]
    rfl
  · intro H hle hcl h3
    refine le_antisymm hle fun g hg => ?_
    choose a haH ha using all H h3 g hg
    have hinv : ∀ m, redPow (m+3) (a m)⁻¹ = redPow (m+3) g⁻¹ := fun m => by
      rw [map_inv, map_inv, ha]
    have t : Filter.Tendsto a Filter.atTop (nhds g) := by
      rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
      refine (tend a g ha).prodMk_nhds ?_
      exact (MulOpposite.continuous_op.tendsto _).comp (tend (fun m => (a m)⁻¹) g⁻¹ hinv)
    exact hcl.mem_of_tendsto t (Filter.Eventually.of_forall haH)
  · let K : Subgroup G := Gamma 1 ⊓ Subgroup.comap
      (Matrix.GeneralLinearGroup.det.comp (redPow 3)) (Subgroup.zpowers (-1))
    have det_eq : ∀ g : G, ((Matrix.GeneralLinearGroup.det.comp (redPow 3)) g : ZMod (2^3))
        = PadicInt.toZModPow 3 g.val.det := by
      intro g
      rw [RingHom.map_det]
      rfl
    have mz : ∀ u : (ZMod (2^3))ˣ, u ∈ Subgroup.zpowers (-1 : (ZMod (2^3))ˣ) ↔ u = 1 ∨ u = -1 := by
      intro u
      constructor
      · rintro ⟨k, rfl⟩
        rcases Int.even_or_odd k with h | h
        · left; exact h.neg_one_zpow
        · right; exact h.neg_one_zpow
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    obtain ⟨d, hd⟩ := mk_unit 2 (by norm_num) !![1, 0; 0, 0]
    have d1 : d ∈ Gamma 1 := by
      rw [mem_iff]; intro i j
      rw [hd, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by norm_num)) _
    have d2 : redPow 2 d = 1 := by
      have : d ∈ Gamma 2 := by
        rw [mem_iff]; intro i j
        rw [hd, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
        exact dvd_mul_right _ _
      exact this
    have ddet : (Matrix.GeneralLinearGroup.det.comp (redPow 3)) d = (ZMod.unitOfCoprime 5 (by norm_num) : (ZMod (2^3))ˣ) := by
      apply Units.ext
      rw [det_eq, hd]
      have : (1 + (2:ℤ_[2])^2 • !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]).det = 5 := by
        simp [Matrix.det_fin_two]
        norm_num
      rw [this, map_ofNat]
      rfl
    have le3 : Gamma 3 ≤ K := by
      intro g hg
      refine ⟨?_, ?_⟩
      · rw [mem_iff] at hg
        change g ∈ Gamma 1
        rw [mem_iff]
        exact fun i j => dvd_trans (pow_dvd_pow 2 (by norm_num)) (hg i j)
      · change (Matrix.GeneralLinearGroup.det.comp (redPow 3)) g ∈ Subgroup.zpowers (-1)
        have : redPow 3 g = 1 := hg
        rw [MonoidHom.comp_apply, this, map_one]
        exact one_mem _
    refine ⟨K, lt_of_le_of_ne inf_le_left ?_, ?_, ?_⟩
    · intro h
      rw [← h] at d1
      have := (mz _).1 d1.2
      rw [ddet] at this
      revert this
      decide
    · exact Subgroup.isClosed_of_isOpen K (Subgroup.isOpen_mono le3 open3)
    · intro g hg
      have key : ∀ u : (ZMod (2^3))ˣ, (u = 1 ∨ u = -1) ∨
          (u * ZMod.unitOfCoprime 5 (by norm_num) = 1 ∨ u * ZMod.unitOfCoprime 5 (by norm_num) = -1) := by
        decide
      rcases key ((Matrix.GeneralLinearGroup.det.comp (redPow 3)) g) with h | h
      · exact ⟨g, ⟨hg, (mz _).2 h⟩, rfl⟩
      · refine ⟨g * d, ⟨(Gamma 1).mul_mem hg d1, (mz _).2 ?_⟩, ?_⟩
        · rw [map_mul, ddet]; exact h
        · rw [map_mul, d2, mul_one]
  · intro A _
    have hu : IsUnit (PadicInt.toZModPow 3 A.val.det) :=
      ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).map _
    have key : ∀ u : (ZMod (2^3))ˣ, u^2 = 1 := by decide
    obtain ⟨u, hu⟩ := hu
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow, map_pow, ← hu, ← Units.val_pow_eq_pow_val, key, Units.val_one]
  · intro A _ B _
    have : (A * B * A⁻¹ * B⁻¹).val.det = 1 := by
      have h : Matrix.GeneralLinearGroup.det (A * B * A⁻¹ * B⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv]
        rw [mul_comm (Matrix.GeneralLinearGroup.det A), mul_inv_cancel_right, mul_inv_cancel]
      exact congrArg Units.val h
    rw [this, map_one]
