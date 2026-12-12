import OMAStatements.S_mo_378894
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_378894 Finset Matrix

namespace OMA.X378894

lemma gram_ext {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → V)
    (h : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (w i) (w j)) :
    ∃ L : V →ₗᵢ[ℝ] V, ∀ i, L (u i) = w i := by
  let Tu : (ι → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ u
  let Tw : (ι → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ w
  have hn : ∀ l, ‖Tu l‖ = ‖Tw l‖ := by
    intro l
    have : ‖Tu l‖ ^ 2 = ‖Tw l‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [Tu, Tw, Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have hker : LinearMap.ker Tu ≤ LinearMap.ker Tw := by
    intro l hl
    rw [LinearMap.mem_ker] at *
    rw [← norm_eq_zero, ← hn, hl, norm_zero]
  let L0 : LinearMap.range Tu →ₗ[ℝ] V :=
    ((LinearMap.ker Tu).liftQ Tw hker).comp (Tu.quotKerEquivRange.symm.toLinearMap)
  have hL0 : ∀ l, L0 ⟨Tu l, LinearMap.mem_range_self Tu l⟩ = Tw l := by
    intro l
    simp [L0]
  let L1 : LinearMap.range Tu →ₗᵢ[ℝ] V := ⟨L0, by
    rintro ⟨s, l, rfl⟩
    rw [hL0]
    simp [hn]⟩
  refine ⟨L1.extend, fun i => ?_⟩
  have hi : Tu (Pi.single i 1) = u i := by simp [Tu]
  have hw : Tw (Pi.single i 1) = w i := by simp [Tw]
  have := L1.extend_apply ⟨Tu (Pi.single i 1), LinearMap.mem_range_self Tu _⟩
  rw [← hi, ← hw]
  exact this.trans (hL0 _)

lemma exists_orth {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → (Fin n → ℝ))
    (h : ∀ i j, u i ⬝ᵥ u j = w i ⬝ᵥ w j) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧ ∀ i, Q *ᵥ u i = w i := by
  obtain ⟨L, hL⟩ := gram_ext (fun i => WithLp.toLp 2 (u i)) (fun i => WithLp.toLp 2 (w i))
    (by intro i j; simp only [EuclideanSpace.inner_toLp_toLp, star_trivial]
        rw [dotProduct_comm, h i j, dotProduct_comm])
  let M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ₗ L.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  have hM : ∀ x y, M x ⬝ᵥ M y = x ⬝ᵥ y := by
    intro x y
    have := L.inner_map_map (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      EuclideanSpace.inner_toLp_toLp] at this
    have e1 : M x = (L (WithLp.toLp 2 x)).ofLp := rfl
    have e2 : M y = (L (WithLp.toLp 2 y)).ofLp := rfl
    rw [e1, e2, dotProduct_comm, this, dotProduct_comm]
  refine ⟨LinearMap.toMatrix' M, ?_, fun i => ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    simp only [transpose_apply, LinearMap.toMatrix'_apply]
    have := hM (Pi.single i 1) (Pi.single j 1)
    rw [dotProduct] at this
    rw [this, one_apply]
    simp [Pi.single_apply, eq_comm]
  · rw [LinearMap.toMatrix'_mulVec]
    show (L (WithLp.toLp 2 (u i))).ofLp = w i
    rw [hL i]

end OMA.X378894

namespace OMA.X378894

lemma mulT {n : ℕ} (Q : Square n) (h : Q.transpose * Q = 1) (i j : Fin n) :
    Q i ⬝ᵥ Q j = if i = j then 1 else 0 := by
  have h2 : Q * Q.transpose = 1 := mul_eq_one_comm.mp h
  have := congrFun (congrFun h2 i) j
  rw [Matrix.mul_apply, one_apply] at this
  rw [← this]
  simp [dotProduct]

lemma colT {n : ℕ} (Q : Square n) (h : Q.transpose * Q = 1) (i j : Fin n) :
    (∑ l, Q l i * Q l j) = if i = j then 1 else 0 := by
  have := congrFun (congrFun h i) j
  rw [Matrix.mul_apply, one_apply] at this
  rw [← this]
  simp

lemma conj1 {m : ℕ} (c d : Frame (m+2)) (hcd : orthoPair c d) (a b : Frame (m+2)) :
    (∃ Q, Completion c d Q ∧ Q 0 = a ∧ Q 1 = b) ↔ orthoPair a b ∧ rowBlock c d a b := by
  constructor
  · rintro ⟨Q, ⟨hQ, hc, hd⟩, rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [mulT Q hQ]; simp
    · rw [mulT Q hQ]; simp
    · rw [mulT Q hQ]; simp
    · exact hc 0
    · exact hd 0
    · exact hc 1
    · exact hd 1
  · rintro ⟨⟨ha, hb, hab⟩, h1, h2, h3, h4⟩
    obtain ⟨hc, hd, hcd'⟩ := hcd
    let e0 : Frame (m+2) := Pi.single 0 1
    let e1 : Frame (m+2) := Pi.single 1 1
    obtain ⟨Q, hQ, hQu⟩ := exists_orth (![e0, e1, a, b] : Fin 4 → Frame (m+2)) ![c, d, e0, e1] (by
      have h01 : (0 : Fin (m+2)) ≠ 1 := by simp
      have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
      have hdc : d ⬝ᵥ c = 0 := by rw [dotProduct_comm]; exact hcd'
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [e0, e1, single_dotProduct, dotProduct_single, ha, hb, hab, hc, hd, hcd', h01,
          h01.symm, hba, hdc, h1, h2, h3, h4])
    have hc0 : Q *ᵥ e0 = c := hQu 0
    have hd0 : Q *ᵥ e1 = d := hQu 1
    have ha0 : Q *ᵥ a = e0 := hQu 2
    have hb0 : Q *ᵥ b = e1 := hQu 3
    refine ⟨Q, ⟨hQ, fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
    · rw [← hc0]; simp [e0, mulVec_single_one]
    · rw [← hd0]; simp [e1, mulVec_single_one]
    · have : Q.transpose *ᵥ (Q *ᵥ a) = a := by rw [mulVec_mulVec, hQ, one_mulVec]
      rw [ha0] at this
      rw [← this]; ext j; simp [e0, mulVec_single_one]
    · have : Q.transpose *ᵥ (Q *ᵥ b) = b := by rw [mulVec_mulVec, hQ, one_mulVec]
      rw [hb0] at this
      rw [← this]; ext j; simp [e1, mulVec_single_one]

end OMA.X378894
open OMA.S_mo_378894 Finset Matrix

namespace OMA.X378894

lemma breaks_mem {n : ℕ} (v w : Frame n) (z : ℝ) (hz : z ∈ breaks v w) : 0 ≤ z ∧ z ≤ 1 := by
  classical
  simp only [breaks, Finset.mem_insert, Finset.mem_filter] at hz
  rcases hz with rfl | rfl | ⟨_, h⟩
  · norm_num
  · norm_num
  · exact h

lemma root_mem {n : ℕ} (v w : Frame n) (i : Fin n) (h0 : 0 ≤ -w i / v i) (h1 : -w i / v i ≤ 1) :
    -w i / v i ∈ breaks v w := by
  classical
  simp only [breaks, Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact Or.inr (Or.inr ⟨⟨i, rfl⟩, h0, h1⟩)

lemma abs_comb (x y l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (h1 : ¬ (0 < x ∧ y < 0))
    (h2 : ¬ (x < 0 ∧ 0 < y)) : |l*x + (1-l)*y| = l*|x| + (1-l)*|y| := by
  have hc : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · exact Or.inl ⟨hx, hy⟩
    · rcases hx.lt_or_eq with hx' | hx'
      · exact absurd ⟨hx', hy⟩ h1
      · exact Or.inr ⟨hx'.ge, hy.le⟩
    · rcases hy.lt_or_eq with hy' | hy'
      · exact absurd ⟨hx, hy'⟩ h2
      · exact Or.inr ⟨hx.le, hy'.ge⟩
    · exact Or.inr ⟨hx.le, hy.le⟩
  have hl1' : 0 ≤ 1 - l := by linarith
  rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (by positivity)]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (by nlinarith)]; ring

lemma edge {n : ℕ} (v w : Frame n) (c : ℝ) (h : ∀ z ∈ breaks v w, c ≤ strip v w z) :
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → c ≤ strip v w s := by
  classical
  intro s hs0 hs1
  set B := breaks v w with hB
  have h0B : (0:ℝ) ∈ B := by simp [hB, breaks]
  have h1B : (1:ℝ) ∈ B := by simp [hB, breaks]
  have hBL : (B.filter (· ≤ s)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0B, hs0⟩⟩
  have hBR : (B.filter (s ≤ ·)).Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1B, hs1⟩⟩
  set L := (B.filter (· ≤ s)).max' hBL with hL
  set R := (B.filter (s ≤ ·)).min' hBR with hR
  have hLm := Finset.mem_filter.mp (Finset.max'_mem _ hBL)
  have hRm := Finset.mem_filter.mp (Finset.min'_mem _ hBR)
  rw [← hL] at hLm
  rw [← hR] at hRm
  have hLmax : ∀ y ∈ B, y ≤ s → y ≤ L := fun y hy hys =>
    Finset.le_max' _ y (Finset.mem_filter.mpr ⟨hy, hys⟩)
  have hRmin : ∀ y ∈ B, s ≤ y → R ≤ y := fun y hy hys =>
    Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hys⟩)
  have hL01 := breaks_mem v w L hLm.1
  have hR01 := breaks_mem v w R hRm.1
  rcases eq_or_lt_of_le (le_trans hLm.2 hRm.2) with hLR | hLR
  · have : s = L := le_antisymm (hLR ▸ hRm.2) hLm.2
    rw [this]; exact h L hLm.1
  set l := (R - s) / (R - L) with hl
  have hRL : 0 < R - L := by linarith
  have hl0 : 0 ≤ l := div_nonneg (by linarith [hRm.2]) hRL.le
  have hl1 : l ≤ 1 := by rw [div_le_one hRL]; linarith [hLm.2]
  have hsl : s = l * L + (1 - l) * R := by
    rw [hl]; field_simp; ring
  have key : ∀ i, |v i * s + w i| = l * |v i * L + w i| + (1 - l) * |v i * R + w i| := by
    intro i
    have hlin : v i * s + w i = l * (v i * L + w i) + (1 - l) * (v i * R + w i) := by
      rw [hsl]; ring
    rw [hlin]
    have nocross : ∀ x y : ℝ, x = v i * L + w i → y = v i * R + w i → ¬ (0 < x ∧ y < 0) := by
      rintro x y rfl rfl ⟨hx, hy⟩
      have hv : v i ≠ 0 := by
        intro hv; rw [hv] at hx hy; linarith
      set r := -w i / v i with hr
      have hwr : w i = - (v i * r) := by rw [hr]; field_simp
      rw [hwr] at hx hy
      have hprod : (L - r) * (R - r) < 0 := by
        have : (v i * L + -(v i * r)) * (v i * R + -(v i * r)) < 0 := mul_neg_of_pos_of_neg hx hy
        have e : (v i * L + -(v i * r)) * (v i * R + -(v i * r)) = v i ^ 2 * ((L - r) * (R - r)) := by
          ring
        rw [e] at this
        have hv2 : 0 < v i ^ 2 := by positivity
        by_contra hc
        push Not at hc
        have := mul_nonneg hv2.le hc
        linarith
      have hLr : L < r := by
        by_contra hc; push Not at hc; nlinarith
      have hrR : r < R := by
        by_contra hc; push Not at hc; nlinarith
      have hrB : r ∈ B := root_mem v w i (by linarith) (by linarith)
      rcases le_total r s with hrs | hrs
      · linarith [hLmax r hrB hrs]
      · linarith [hRmin r hrB hrs]
    have nocross2 : ¬ (v i * L + w i < 0 ∧ 0 < v i * R + w i) := by
      rintro ⟨hx, hy⟩
      have hv : v i ≠ 0 := by
        intro hv; rw [hv] at hx hy; linarith
      set r := -w i / v i with hr
      have hwr : w i = - (v i * r) := by rw [hr]; field_simp
      rw [hwr] at hx hy
      have hprod : (L - r) * (R - r) < 0 := by
        have : (v i * L + -(v i * r)) * (v i * R + -(v i * r)) < 0 := mul_neg_of_neg_of_pos hx hy
        have e : (v i * L + -(v i * r)) * (v i * R + -(v i * r)) = v i ^ 2 * ((L - r) * (R - r)) := by
          ring
        rw [e] at this
        have hv2 : 0 < v i ^ 2 := by positivity
        by_contra hc
        push Not at hc
        have := mul_nonneg hv2.le hc
        linarith
      have hLr : L < r := by
        by_contra hc; push Not at hc; nlinarith
      have hrR : r < R := by
        by_contra hc; push Not at hc; nlinarith
      have hrB : r ∈ B := root_mem v w i (by linarith) (by linarith)
      rcases le_total r s with hrs | hrs
      · linarith [hLmax r hrB hrs]
      · linarith [hRmin r hrB hrs]
    exact abs_comb _ _ l hl0 hl1 (nocross _ _ rfl rfl) nocross2
  have hs : strip v w s = l * strip v w L + (1 - l) * strip v w R := by
    simp only [strip, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => key i)
  rw [hs]
  have := h L hLm.1
  have := h R hRm.1
  nlinarith

end OMA.X378894

namespace OMA.X378894

lemma ps_nonneg {n : ℕ} (a b : Frame n) (x y : ℝ) : 0 ≤ planeSum a b x y :=
  Finset.sum_nonneg (fun i _ => abs_nonneg _)

lemma ps_smul {n : ℕ} (a b : Frame n) (μ x y : ℝ) :
    planeSum a b (μ * x) (μ * y) = |μ| * planeSum a b x y := by
  simp only [planeSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← abs_mul]; ring_nf

lemma strip_eq {n : ℕ} (a b : Frame n) (s z : ℝ) :
    strip (fun i => a i - s * b i) (fun i => s * b i) z = planeSum a b z (s * (1 - z)) := by
  simp only [strip, planeSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring_nf

lemma diamond {n : ℕ} (a b : Frame n) (c : ℝ) (hF : finiteFloor a b c) :
    ∀ x y, c * (|x| + |y|) ≤ planeSum a b x y := by
  have hE : ∀ s ∈ ({(-1:ℝ), 1} : Finset ℝ), ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      c ≤ strip (fun i => a i - s * b i) (fun i => s * b i) z :=
    fun s hs => edge _ _ c (hF s hs)
  intro x y
  by_cases hr0 : |x| + |y| = 0
  · rw [hr0, mul_zero]; exact ps_nonneg a b x y
  have hr : 0 < |x| + |y| := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
  set r := |x| + |y| with hrdef
  set σ : ℝ := if 0 ≤ x then 1 else -1 with hσ
  have e1 : |x| = σ * x := by
    rw [hσ]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  set s : ℝ := if 0 ≤ σ * y then 1 else -1 with hs
  have e2 : |y| = s * (σ * y) := by
    have : |y| = |σ * y| := by
      rw [abs_mul]; rw [hσ]; split_ifs <;> simp
    rw [this, hs]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hs2 : s * s = 1 := by rw [hs]; split_ifs <;> norm_num
  have hsmem : s ∈ ({(-1:ℝ), 1} : Finset ℝ) := by rw [hs]; split_ifs <;> simp
  set z := |x| / r with hz
  have hrz : r * z = |x| := by rw [hz]; field_simp
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by rw [hz, div_le_one hr]; linarith [abs_nonneg y]
  have hcz := hE s hsmem z hz0 hz1
  have key : ∀ i, a i * x + b i * y = (σ * r) * ((a i - s * b i) * z + s * b i) := by
    intro i
    calc a i * x + b i * y = (σ * σ) * (a i * x) + (σ * σ) * (s * s) * (b i * y) := by
          rw [hσ2, hs2]; ring
      _ = σ * (a i * (σ * x) + s * b i * (s * (σ * y))) := by ring
      _ = σ * ((a i - s * b i) * |x| + s * b i * (|x| + |y|)) := by rw [← e1, ← e2]; ring
      _ = σ * ((a i - s * b i) * (r * z) + s * b i * r) := by rw [hrz]
      _ = (σ * r) * ((a i - s * b i) * z + s * b i) := by ring
  have hps : planeSum a b x y = r * strip (fun i => a i - s * b i) (fun i => s * b i) z := by
    simp only [planeSum, strip, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [key i, abs_mul, abs_mul]
    have : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
    rw [this, abs_of_pos hr, one_mul]
  rw [hps]
  exact mul_le_mul_of_nonneg_left hcz hr.le |>.trans_eq' (mul_comm _ _) |> fun h => by linarith

lemma floor_of_bound {n : ℕ} (a b : Frame n) (c : ℝ)
    (h : ∀ x y, c * (|x| + |y|) ≤ planeSum a b x y) : finiteFloor a b c := by
  intro s hs z hz
  obtain ⟨hz0, hz1⟩ := breaks_mem _ _ z hz
  rw [strip_eq]
  have hs1 : |s| = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp
  have := h z (s * (1 - z))
  rw [abs_mul, hs1, abs_of_nonneg hz0, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - z)] at this
  linarith

lemma poly_to_finite {n : ℕ} (a b : Frame n) (v : ℝ) (h : polynomialFloor a b v) :
    finiteFloor a b v := by
  classical
  obtain ⟨h10, h01, hj⟩ := h
  intro s hs z hz
  have hs1 : |s| = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp
  have hss : s * s = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num
  have hz' := hz
  simp only [breaks, Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and] at hz'
  have case0 : v ≤ strip (fun i => a i - s * b i) (fun i => s * b i) 0 := by
    rw [strip_eq]
    have : planeSum a b 0 (s * (1 - 0)) = planeSum a b 0 1 := by
      have := ps_smul a b s 0 1
      rw [mul_zero, mul_one, hs1, one_mul] at this
      rw [sub_zero, mul_one]; exact this
    rw [this]; exact h01
  rcases hz' with rfl | rfl | ⟨⟨j, rfl⟩, hz0, hz1⟩
  · exact case0
  · rw [strip_eq]
    simpa using h10
  · by_cases hD : a j - s * b j = 0
    · simp only [hD, div_zero]
      exact case0
    set z := -(s * b j) / (a j - s * b j) with hzd
    set μ := -s / (a j - s * b j) with hμ
    have hzμ : z = μ * b j := by rw [hzd, hμ]; ring
    have hzμ2 : s * (1 - z) = μ * (-a j) := by
      rw [hzd, hμ]; field_simp
      ring
    rw [strip_eq, hzμ2, hzμ, ps_smul]
    have hz1' : z ≤ 1 := hz1
    have hz0' : 0 ≤ z := hz0
    have hsum : |μ| * (|b j| + |a j|) = 1 := by
      have : |z| + |s * (1 - z)| = 1 := by
        rw [abs_mul, hs1, abs_of_nonneg hz0', abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - z)]; ring
      rw [hzμ2, hzμ, abs_mul, abs_mul, abs_neg] at this
      linarith
    have := hj j
    calc v = |μ| * (v * (|b j| + |a j|)) := by rw [← mul_assoc, mul_comm |μ| v, mul_assoc, hsum, mul_one]
      _ ≤ |μ| * planeSum a b (b j) (-a j) := mul_le_mul_of_nonneg_left this (abs_nonneg _)

lemma nam_iff {n : ℕ} (a b : Frame n) (t : ℝ) (ht : 0 < t) :
    normAtMost a b t ↔ ∀ x y, t⁻¹ * (|x| + |y|) ≤ planeSum a b x y := by
  constructor
  · intro h x y; rw [inv_mul_le_iff₀ ht]; exact h x y
  · intro h x y; have := h x y; rwa [inv_mul_le_iff₀ ht] at this

lemma bound_to_poly {n : ℕ} (a b : Frame n) (v : ℝ)
    (h : ∀ x y, v * (|x| + |y|) ≤ planeSum a b x y) : polynomialFloor a b v := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · simpa using h 1 0
  · simpa using h 0 1
  · have := h (b j) (-a j); rwa [abs_neg] at this

lemma conj2 {m : ℕ} (c d : Frame (m+2)) (hcd : orthoPair c d) (t : ℝ) (ht : 0 < t) :
    (∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) t) ↔
      ∃ a b, orthoPair a b ∧ rowBlock c d a b ∧ polynomialFloor a b t⁻¹ := by
  constructor
  · rintro ⟨Q, hQ, hn⟩
    obtain ⟨h1, h2⟩ := (conj1 c d hcd (Q 0) (Q 1)).mp ⟨Q, hQ, rfl, rfl⟩
    exact ⟨Q 0, Q 1, h1, h2, bound_to_poly _ _ _ ((nam_iff _ _ t ht).mp hn)⟩
  · rintro ⟨a, b, h1, h2, hp⟩
    obtain ⟨Q, hQ, rfl, rfl⟩ := (conj1 c d hcd a b).mpr ⟨h1, h2⟩
    exact ⟨Q, hQ, (nam_iff _ _ t ht).mpr (diamond _ _ _ (poly_to_finite _ _ _ hp))⟩

end OMA.X378894

namespace OMA.X378894

lemma entry_bd (k : ℕ) (u : Digit k) : |entry k u| ≤ 1 := by
  have hu : (u.val : ℝ) ≤ 2 * ((k:ℝ) + 1) := by
    have := u.isLt
    have : u.val ≤ 2 * (k + 1) := by omega
    exact_mod_cast this
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  rw [entry, abs_le]
  constructor
  · have : 0 ≤ (u.val : ℝ) / ((k:ℝ) + 1) := by positivity
    linarith
  · have : (u.val : ℝ) / ((k:ℝ) + 1) ≤ 2 := by rw [div_le_iff₀ hk]; linarith
    linarith

lemma round_exists (k : ℕ) (q : ℝ) (hq : |q| ≤ 1) : ∃ u : Digit k, |entry k u - q| ≤ eps k := by
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  obtain ⟨hq1, hq2⟩ := abs_le.mp hq
  set y := (q + 1) * ((k:ℝ) + 1) with hy
  have hy0 : 0 ≤ y := by rw [hy]; apply mul_nonneg <;> linarith
  have hfl : ⌊y⌋₊ < 2 * (k + 1) + 1 := by
    have : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
    have h2 : y ≤ 2 * ((k:ℝ) + 1) := by rw [hy]; nlinarith
    have : (⌊y⌋₊ : ℝ) < ((2 * (k + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨⟨⌊y⌋₊, hfl⟩, ?_⟩
  have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  simp only [entry, eps]
  rw [abs_le]
  have e1 : (⌊y⌋₊ : ℝ) / ((k:ℝ) + 1) ≤ q + 1 := by
    rw [div_le_iff₀ hk]; linarith
  have e2 : q + 1 - 1 / ((k:ℝ) + 1) < (⌊y⌋₊ : ℝ) / ((k:ℝ) + 1) := by
    rw [show q + 1 - 1 / ((k:ℝ) + 1) = (y - 1) / ((k:ℝ) + 1) by rw [hy]; field_simp]
    exact div_lt_div_of_pos_right (by linarith) hk
  constructor <;> linarith

lemma orth_bd {n : ℕ} (Q : Square n) (h : Q.transpose * Q = 1) (i j : Fin n) : |Q i j| ≤ 1 := by
  have := colT Q h j j
  simp only [if_true] at this
  have hle : Q i j * Q i j ≤ ∑ l, Q l j * Q l j :=
    Finset.single_le_sum (f := fun l => Q l j * Q l j) (fun l _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [this] at hle
  rw [← sq_le_one_iff_abs_le_one, sq]
  exact hle

lemma ps_close {n : ℕ} (a a' b b' : Frame n) (e : ℝ) (ha : ∀ i, |a' i - a i| ≤ e)
    (hb : ∀ i, |b' i - b i| ≤ e) (x y : ℝ) :
    planeSum a b x y ≤ planeSum a' b' x y + n * e * (|x| + |y|) := by
  have : ∀ i, |a i * x + b i * y| ≤ |a' i * x + b' i * y| + e * (|x| + |y|) := by
    intro i
    have e1 : a i * x + b i * y = (a' i * x + b' i * y) - ((a' i - a i) * x + (b' i - b i) * y) := by
      ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := ha i; have := hb i
    nlinarith [abs_nonneg x, abs_nonneg y, abs_nonneg (a' i - a i), abs_nonneg (b' i - b i)]
  calc planeSum a b x y ≤ ∑ i, (|a' i * x + b' i * y| + e * (|x| + |y|)) :=
        Finset.sum_le_sum (fun i _ => this i)
    _ = planeSum a' b' x y + n * e * (|x| + |y|) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, planeSum]; ring

lemma gram_close {n : ℕ} (Q Q' : Square n) (e : ℝ) (hQ : ∀ i j, |Q i j| ≤ 1)
    (hQ' : ∀ i j, |Q' i j| ≤ 1) (hd : ∀ i j, |Q' i j - Q i j| ≤ e) (i j : Fin n) :
    |OMA.S_mo_378894.gram Q' i j - OMA.S_mo_378894.gram Q i j| ≤ 2 * n * e := by
  simp only [OMA.S_mo_378894.gram]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ l, |Q' l i * Q' l j - Q l i * Q l j| ≤ 2 * e := by
    intro l
    have e1 : Q' l i * Q' l j - Q l i * Q l j = (Q' l i - Q l i) * Q' l j + Q l i * (Q' l j - Q l j) := by
      ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := hd l i; have h2 := hd l j; have h3 := hQ' l j; have h4 := hQ l i
    nlinarith [abs_nonneg (Q' l i - Q l i), abs_nonneg (Q' l j), abs_nonneg (Q l i),
      abs_nonneg (Q' l j - Q l j)]
  calc ∑ l, |Q' l i * Q' l j - Q l i * Q l j| ≤ ∑ _l : Fin n, 2 * e :=
        Finset.sum_le_sum (fun l _ => this l)
    _ = 2 * n * e := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma passes_of_feas {m : ℕ} (c d : Frame (m+2)) (w : ℝ) (Q : Square (m+2))
    (hQ : Completion c d Q) (hw : ∀ x y, w * (|x| + |y|) ≤ planeSum (Q 0) (Q 1) x y) (k : ℕ) :
    passes c d w k := by
  obtain ⟨hO, hc, hd⟩ := hQ
  have hb := orth_bd Q hO
  choose z hz using fun i j => round_exists k (Q i j) (hb i j)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i j
    have hg : OMA.S_mo_378894.gram Q i j = if i = j then 1 else 0 := colT Q hO i j
    rw [← hg]
    have := gram_close Q (decode k z) (eps k) hb (fun i j => entry_bd k (z i j)) (fun i j => hz i j) i j
    exact this
  · intro i
    exact ⟨by rw [← hc i]; exact hz i 0, by rw [← hd i]; exact hz i 1⟩
  · apply floor_of_bound
    intro x y
    have := ps_close (Q 0) (decode k z 0) (Q 1) (decode k z 1) (eps k) (fun i => hz 0 i)
      (fun i => hz 1 i) x y
    have h2 := hw x y
    have : ((m + 2 : ℕ) : ℝ) = (m + 2 : ℕ) := rfl
    push_cast at *
    nlinarith

lemma passes_mono {m : ℕ} (c d : Frame (m+2)) (w w' : ℝ) (hw : w' ≤ w) (k : ℕ)
    (h : passes c d w k) : passes c d w' k := by
  obtain ⟨z, h1, h2, h3⟩ := h
  refine ⟨z, h1, h2, ?_⟩
  intro s hs t ht
  have := h3 s hs t ht
  linarith

end OMA.X378894

namespace OMA.X378894

open Filter Topology

lemma ps_tendsto {n : ℕ} (A B : ℕ → Frame n) (a b : Frame n)
    (hA : ∀ i, Tendsto (fun k => A k i) atTop (𝓝 (a i)))
    (hB : ∀ i, Tendsto (fun k => B k i) atTop (𝓝 (b i))) (x y : ℝ) :
    Tendsto (fun k => planeSum (A k) (B k) x y) atTop (𝓝 (planeSum a b x y)) := by
  simp only [planeSum]
  refine tendsto_finset_sum _ (fun i _ => ?_)
  exact (((hA i).mul_const x).add ((hB i).mul_const y)).abs

lemma limit_lemma {m : ℕ} (c d : Frame (m+2)) (w : ℝ) (Qs : ℕ → Square (m+2)) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ k i j, |Qs k i j| ≤ 1)
    (hg : ∀ k i j, |OMA.S_mo_378894.gram (Qs k) i j - (if i = j then 1 else 0)| ≤ e k)
    (hc : ∀ k i, |Qs k i 0 - c i| ≤ e k ∧ |Qs k i 1 - d i| ≤ e k)
    (hf : ∀ k x y, (w - e k) * (|x| + |y|) ≤ planeSum (Qs k 0) (Qs k 1) x y) :
    ∃ Q, Completion c d Q ∧ ∀ x y, w * (|x| + |y|) ≤ planeSum (Q 0) (Q 1) x y := by
  let X : ℕ → (Fin (m+2) → Fin (m+2) → ℝ) := fun k i j => Qs k i j
  have hX : ∀ k, X k ∈ Metric.closedBall (0 : Fin (m+2) → Fin (m+2) → ℝ) 1 := by
    intro k
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs]
    exact hb k i j
  obtain ⟨Q, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hX
  have hij : ∀ i j, Tendsto (fun k => Qs (φ k) i j) atTop (𝓝 (Q i j)) := by
    intro i j
    have h1 := tendsto_pi_nhds.mp hlim i
    exact tendsto_pi_nhds.mp h1 j
  have heφ : Tendsto (fun k => e (φ k)) atTop (𝓝 0) := he.comp hφ.tendsto_atTop
  have hgram : ∀ i j, (∑ l, Q l i * Q l j) = if i = j then 1 else 0 := by
    intro i j
    have hT : Tendsto (fun k => |OMA.S_mo_378894.gram (Qs (φ k)) i j - (if i = j then 1 else 0)|)
        atTop (𝓝 |(∑ l, Q l i * Q l j) - (if i = j then 1 else 0)|) := by
      refine (Tendsto.sub ?_ tendsto_const_nhds).abs
      simp only [OMA.S_mo_378894.gram]
      exact tendsto_finset_sum _ (fun l _ => (hij l i).mul (hij l j))
    have := le_of_tendsto_of_tendsto' hT heφ (fun k => hg (φ k) i j)
    have := abs_nonpos_iff.mp this
    linarith
  have hcol : ∀ i, Q i 0 = c i ∧ Q i 1 = d i := by
    intro i
    constructor
    · have hT : Tendsto (fun k => |Qs (φ k) i 0 - c i|) atTop (𝓝 |Q i 0 - c i|) :=
        ((hij i 0).sub tendsto_const_nhds).abs
      have := le_of_tendsto_of_tendsto' hT heφ (fun k => (hc (φ k) i).1)
      have := abs_nonpos_iff.mp this
      linarith
    · have hT : Tendsto (fun k => |Qs (φ k) i 1 - d i|) atTop (𝓝 |Q i 1 - d i|) :=
        ((hij i 1).sub tendsto_const_nhds).abs
      have := le_of_tendsto_of_tendsto' hT heφ (fun k => (hc (φ k) i).2)
      have := abs_nonpos_iff.mp this
      linarith
  refine ⟨Matrix.of Q, ⟨?_, fun i => (hcol i).1, fun i => (hcol i).2⟩, fun x y => ?_⟩
  · ext i j
    rw [Matrix.mul_apply, one_apply]
    simp only [transpose_apply, of_apply]
    exact hgram i j
  · have hT := ps_tendsto (fun k => Qs (φ k) 0) (fun k => Qs (φ k) 1) (Q 0) (Q 1)
      (fun i => hij 0 i) (fun i => hij 1 i) x y
    have hL : Tendsto (fun k => (w - e (φ k)) * (|x| + |y|)) atTop (𝓝 ((w - 0) * (|x| + |y|))) :=
      (tendsto_const_nhds.sub heφ).mul_const _
    rw [sub_zero] at hL
    exact le_of_tendsto_of_tendsto' hL hT (fun k => hf (φ k) x y)

lemma eps_tendsto : Tendsto (fun k : ℕ => eps k) atTop (𝓝 0) := by
  simp only [eps]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma eps_pos (k : ℕ) : 0 < eps k := by simp only [eps]; positivity

lemma feas_of_passes {m : ℕ} (c d : Frame (m+2)) (w : ℝ) (h : ∀ k, passes c d w k) :
    ∃ Q, Completion c d Q ∧ ∀ x y, w * (|x| + |y|) ≤ planeSum (Q 0) (Q 1) x y := by
  choose z hz using h
  have hn : (0:ℝ) ≤ ((m+2 : ℕ) : ℝ) := by positivity
  refine limit_lemma c d w (fun k => decode k (z k)) (fun k => 2 * ((m+2 : ℕ) : ℝ) * eps k) ?_
    (fun k i j => entry_bd k (z k i j)) (fun k i j => (hz k).1 i j) ?_ ?_
  · have := eps_tendsto.const_mul (2 * ((m+2 : ℕ) : ℝ))
    rwa [mul_zero] at this
  · intro k i
    have h1 := ((hz k).2.1 i).1
    have h2 := ((hz k).2.1 i).2
    have he := eps_pos k
    have : eps k ≤ 2 * ((m+2 : ℕ) : ℝ) * eps k := by
      have : (1:ℝ) ≤ 2 * ((m+2 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    exact ⟨h1.trans this, h2.trans this⟩
  · intro k x y
    have := diamond _ _ _ (hz k).2.2 x y
    have he := eps_pos k
    have hxy : 0 ≤ |x| + |y| := by positivity
    have : (w - 2 * ((m+2 : ℕ) : ℝ) * eps k) * (|x| + |y|) ≤
        (w - ((m+2 : ℕ) : ℝ) * eps k) * (|x| + |y|) := by
      apply mul_le_mul_of_nonneg_right _ hxy
      nlinarith
    exact this.trans (by simpa using (diamond _ _ _ (hz k).2.2 x y))

end OMA.X378894

namespace OMA.X378894

open Filter Topology

lemma ps_ge_x {n : ℕ} (a b : Frame n) (ha : a ⬝ᵥ a = 1) (hab : a ⬝ᵥ b = 0)
    (hb1 : ∀ i, |a i| ≤ 1) (x y : ℝ) : |x| ≤ planeSum a b x y := by
  have e : (∑ i, a i * (a i * x + b i * y)) = x := by
    have : (∑ i, a i * (a i * x + b i * y)) = (a ⬝ᵥ a) * x + (a ⬝ᵥ b) * y := by
      simp only [dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this, ha, hab]; ring
  calc |x| = |∑ i, a i * (a i * x + b i * y)| := by rw [e]
    _ ≤ ∑ i, |a i * (a i * x + b i * y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ planeSum a b x y := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [abs_mul]
        have := hb1 i
        have := abs_nonneg (a i * x + b i * y)
        nlinarith

lemma feas_two {m : ℕ} (c d : Frame (m+2)) (hcd : orthoPair c d) :
    ∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) 2 := by
  obtain ⟨hc, hd, hcd'⟩ := hcd
  let e0 : Frame (m+2) := Pi.single 0 1
  let e1 : Frame (m+2) := Pi.single 1 1
  obtain ⟨Q, hQ, hQu⟩ := exists_orth (![e0, e1] : Fin 2 → Frame (m+2)) ![c, d] (by
    have h01 : (0 : Fin (m+2)) ≠ 1 := by simp
    have hdc : d ⬝ᵥ c = 0 := by rw [dotProduct_comm]; exact hcd'
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e0, e1, single_dotProduct, hc, hd, hcd', hdc, h01, h01.symm])
  have hc0 : Q *ᵥ e0 = c := hQu 0
  have hd0 : Q *ᵥ e1 = d := hQu 1
  refine ⟨Q, ⟨hQ, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [← hc0]; simp [e0]
  · rw [← hd0]; simp [e1]
  · have hb := orth_bd Q hQ
    have h00 := mulT Q hQ 0 0
    have h01 := mulT Q hQ 0 1
    have h11 := mulT Q hQ 1 1
    have h10 := mulT Q hQ 1 0
    have hne : (0 : Fin (m+2)) ≠ 1 := by simp
    simp only [if_true, hne, hne.symm, if_false] at h00 h01 h11 h10
    intro x y
    have hx := ps_ge_x (Q 0) (Q 1) h00 h01 (fun i => hb 0 i) x y
    have hy := ps_ge_x (Q 1) (Q 0) h11 h10 (fun i => hb 1 i) y x
    have : planeSum (Q 1) (Q 0) y x = planeSum (Q 0) (Q 1) x y := by
      simp only [planeSum]; exact Finset.sum_congr rfl (fun i _ => by ring_nf)
    rw [this] at hy
    linarith

lemma feas_lb {m : ℕ} (c d : Frame (m+2)) (t : ℝ) (Q : Square (m+2)) (hQ : Completion c d Q)
    (hn : normAtMost (Q 0) (Q 1) t) : 1 / ((m:ℝ) + 2) ≤ t := by
  have hb := orth_bd Q hQ.1
  have h := hn 1 0
  have hs : planeSum (Q 0) (Q 1) 1 0 ≤ (m:ℝ) + 2 := by
    simp only [planeSum, mul_one, mul_zero, add_zero]
    calc ∑ i, |Q 0 i| ≤ ∑ _i : Fin (m+2), (1:ℝ) := Finset.sum_le_sum (fun i _ => hb 0 i)
      _ = (m:ℝ) + 2 := by simp
  have hs0 := ps_nonneg (Q 0) (Q 1) 1 0
  simp only [abs_one, abs_zero, add_zero] at h
  have ht : 0 < t := by
    by_contra hc; push Not at hc; nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma conj3 {m : ℕ} (c d : Frame (m+2)) (hcd : orthoPair c d) :
    ∃ v : ℝ, 0<v ∧ Filter.Tendsto (fun k => (estimate c d k)⁻¹) Filter.atTop (𝓝 v) ∧
      (∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) v) ∧
      (∀ t : ℝ, (∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) t) ↔ v≤t) ∧
      (∀ t : ℝ, 0<t → ((∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) t) ↔
        ∀ k : ℕ, passes c d t⁻¹ k)) := by
  set F : Set ℝ := {t | ∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) t} with hF
  have h5 : ∀ t : ℝ, 0 < t → (t ∈ F ↔ ∀ k : ℕ, passes c d t⁻¹ k) := by
    intro t ht
    constructor
    · rintro ⟨Q, hQ, hn⟩ k
      exact passes_of_feas c d t⁻¹ Q hQ ((nam_iff _ _ t ht).mp hn) k
    · intro h
      obtain ⟨Q, hQ, hw⟩ := feas_of_passes c d t⁻¹ h
      exact ⟨Q, hQ, (nam_iff _ _ t ht).mpr hw⟩
  have hlb : ∀ t ∈ F, 1 / ((m:ℝ) + 2) ≤ t := by
    rintro t ⟨Q, hQ, hn⟩; exact feas_lb c d t Q hQ hn
  have hmono : ∀ t t' : ℝ, t ≤ t' → t ∈ F → t' ∈ F := by
    rintro t t' htt ⟨Q, hQ, hn⟩
    refine ⟨Q, hQ, fun x y => (hn x y).trans ?_⟩
    exact mul_le_mul_of_nonneg_right htt (ps_nonneg _ _ _ _)
  have h2 : (2:ℝ) ∈ F := feas_two c d hcd
  have hne : F.Nonempty := ⟨2, h2⟩
  have hbdd : BddBelow F := ⟨1 / ((m:ℝ) + 2), hlb⟩
  set v := sInf F with hvdef
  have hvlb : 1 / ((m:ℝ) + 2) ≤ v := le_csInf hne hlb
  have hvpos : 0 < v := lt_of_lt_of_le (by positivity) hvlb
  have hvF : v ∈ F := by
    have hk : ∀ k : ℕ, v + 1 / ((k:ℝ) + 1) ∈ F := by
      intro k
      have hpk : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
      obtain ⟨t, htF, htlt⟩ := exists_lt_of_csInf_lt hne
        (show sInf F < v + 1 / ((k:ℝ) + 1) by rw [← hvdef]; linarith)
      exact hmono t _ htlt.le htF
    choose Q hQ hn using hk
    have hpos : ∀ k : ℕ, 0 < v + 1 / ((k:ℝ) + 1) := fun k => by positivity
    have hle : ∀ k : ℕ, (v + 1 / ((k:ℝ) + 1))⁻¹ ≤ v⁻¹ := by
      intro k
      have hpk : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
      exact inv_anti₀ hvpos (by linarith)
    have he : Tendsto (fun k : ℕ => v⁻¹ - (v + 1 / ((k:ℝ) + 1))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => v + 1 / ((k:ℝ) + 1)) atTop (𝓝 (v + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      have h2 := (tendsto_const_nhds (x := v⁻¹)).sub (h1.inv₀ hvpos.ne')
      rwa [sub_self] at h2
    have hg : ∀ (k : ℕ) (i j : Fin (m+2)), |OMA.S_mo_378894.gram (Q k) i j -
        (if i = j then 1 else 0)| ≤ v⁻¹ - (v + 1 / ((k:ℝ) + 1))⁻¹ := by
      intro k i j
      rw [show OMA.S_mo_378894.gram (Q k) i j = (∑ l, Q k l i * Q k l j) from rfl,
        colT (Q k) (hQ k).1 i j, sub_self, abs_zero]
      linarith [hle k]
    have hc : ∀ (k : ℕ) (i : Fin (m+2)), |Q k i 0 - c i| ≤ v⁻¹ - (v + 1 / ((k:ℝ) + 1))⁻¹ ∧
        |Q k i 1 - d i| ≤ v⁻¹ - (v + 1 / ((k:ℝ) + 1))⁻¹ := by
      intro k i
      rw [(hQ k).2.1 i, (hQ k).2.2 i]
      simp only [sub_self, abs_zero]
      exact ⟨by linarith [hle k], by linarith [hle k]⟩
    have hf : ∀ (k : ℕ) (x y : ℝ), (v⁻¹ - (v⁻¹ - (v + 1 / ((k:ℝ) + 1))⁻¹)) * (|x| + |y|) ≤
        planeSum (Q k 0) (Q k 1) x y := by
      intro k x y
      have := (nam_iff _ _ _ (hpos k)).mp (hn k) x y
      rw [show v⁻¹ - (v⁻¹ - (v + 1 / ((k:ℝ) + 1))⁻¹) = (v + 1 / ((k:ℝ) + 1))⁻¹ by ring]
      exact this
    obtain ⟨Q', hQ', hw⟩ := limit_lemma c d v⁻¹ Q (fun k => v⁻¹ - (v + 1 / ((k:ℝ) + 1))⁻¹) he
      (fun k => orth_bd (Q k) (hQ k).1) hg hc hf
    exact ⟨Q', hQ', (nam_iff _ _ v hvpos).mpr hw⟩
  have h4 : ∀ t : ℝ, t ∈ F ↔ v ≤ t := by
    intro t
    exact ⟨fun ht => csInf_le hbdd ht, fun ht => hmono v t ht hvF⟩
  refine ⟨v, hvpos, ?_, hvF, h4, h5⟩
  -- the limit
  set W := v⁻¹ with hW
  have hWpos : 0 < W := inv_pos.mpr hvpos
  have hWpass : ∀ l, passes c d W l := (h5 v hvpos).mp hvF
  have hWle : W ≤ (m:ℝ) + 2 := by
    rw [hW, inv_le_comm₀ hvpos (by positivity)]
    simpa using hvlb
  have lower : ∀ k : ℕ, W - 1 / ((k:ℝ) + 1) < estimate c d k := by
    intro k
    have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
    set y := W * ((k:ℝ) + 1) with hy
    have hy0 : 0 ≤ y := by positivity
    set j0 := ⌊y⌋₊ with hj0
    have hj1 : (j0 : ℝ) ≤ y := Nat.floor_le hy0
    have hj2 : y < (j0 : ℝ) + 1 := Nat.lt_floor_add_one y
    have hmem : j0 ∈ trials c d k := by
      simp only [trials, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      right
      refine ⟨?_, fun l _ => passes_mono c d W _ ?_ l (hWpass l)⟩
      · have : (j0 : ℝ) < (((k+1)*(m+2)+1 : ℕ) : ℝ) := by
          push_cast
          nlinarith
        exact_mod_cast this
      · rw [div_le_iff₀ hk]; linarith
    have hle : j0 ≤ (trials c d k).max' ⟨0, by simp [trials]⟩ := Finset.le_max' _ _ hmem
    have hle' : (j0 : ℝ) / ((k:ℝ) + 1) ≤ estimate c d k := by
      simp only [estimate]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hk.le
    have : W - 1 / ((k:ℝ) + 1) < (j0 : ℝ) / ((k:ℝ) + 1) := by
      rw [show W - 1 / ((k:ℝ) + 1) = (y - 1) / ((k:ℝ) + 1) by rw [hy]; field_simp]
      exact div_lt_div_of_pos_right (by linarith) hk
    linarith
  have upper : ∀ b : ℝ, W < b → ∀ᶠ k in atTop, estimate c d k < b := by
    intro b hb
    have hbpos : 0 < b := hWpos.trans hb
    have hnot : b⁻¹ ∉ F := by
      rw [h4]
      push Not
      rw [inv_lt_comm₀ hbpos hvpos]
      exact hb
    rw [h5 b⁻¹ (inv_pos.mpr hbpos), inv_inv] at hnot
    push Not at hnot
    obtain ⟨l0, hl0⟩ := hnot
    rw [eventually_atTop]
    refine ⟨l0, fun k hk => ?_⟩
    have hk' : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have hmem := Finset.max'_mem (trials c d k) ⟨0, by simp [trials]⟩
    simp only [estimate]
    set j := (trials c d k).max' ⟨0, by simp [trials]⟩
    simp only [trials, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hmem
    rcases hmem with h0 | ⟨_, hp⟩
    · rw [h0]; simpa using hbpos
    · by_contra hc
      push Not at hc
      exact hl0 (passes_mono c d _ b hc l0 (hp l0 hk))
  have hlim : Tendsto (fun k => estimate c d k) atTop (𝓝 W) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => upper b hb⟩
    have := (tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat)).2 (W - a) (by linarith)
    filter_upwards [this] with k hk
    linarith [lower k]
  have := hlim.inv₀ hWpos.ne'
  rwa [hW, inv_inv] at this

end OMA.X378894

theorem OMA.solution : type_of% @OMA.S_mo_378894.main := by
  intro m c d hcd
  exact ⟨OMA.X378894.conj1 c d hcd, OMA.X378894.conj2 c d hcd, OMA.X378894.conj3 c d hcd⟩
