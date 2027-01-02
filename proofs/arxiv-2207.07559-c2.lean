import OMAStatements.S_arxiv_2207_07559_c2

open OMA.S_arxiv_2207_07559_c2

private theorem radialDiff {a b d δ r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ δ) (hb' : b ≤ δ)
    (hd : 0 ≤ d) (ht : a ≤ d + b)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : r ≤ 2) (hs' : s ≤ 2)
    (h₁ : r * support a = 1) (h₂ : s * support b = 1) :
    r - s ≤ 4 * δ * d := by
  have hl : support b - support a ≤ δ * d := by
    unfold support
    linarith [mul_le_mul (show a-b ≤ d by linarith)
      (show a+b ≤ 2*δ by linarith) (add_nonneg ha hb) hd]
  calc
    r - s = r * s * (support b - support a) := by
      calc
        _ = r * (s * support b) - s * (r * support a) := by rw [h₁, h₂, mul_one, mul_one]
        _ = _ := by ring
    _ ≤ r * s * (δ*d) := mul_le_mul_of_nonneg_left hl (mul_nonneg hr hs)
    _ ≤ 2 * 2 * (δ*d) := mul_le_mul_of_nonneg_right
      (mul_le_mul hr' hs' hs (by norm_num)) (mul_nonneg (ha.trans ha') hd)
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_07559_c2.main := by
  classical
  intro X _ _ δ hδ hδ'
  obtain ⟨s, _, hs, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hδ
  let S := hs.toFinset
  have cover (x : X) : ∃ p ∈ S, dist x p < δ := by
    obtain ⟨p, hp, hd⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact ⟨p, hs.mem_toFinset.mpr hp, Metric.mem_ball.mp hd⟩
  have closest (x : X) : ∃ q ∈ S, ∀ p ∈ S, dist x q ≤ dist x p := by
    obtain ⟨p, hp, _⟩ := cover x
    exact S.exists_min_image (dist x) ⟨p, hp⟩
  choose q hq hmin using closest
  let a (x : X) := dist x (q x)
  have ha (x : X) : 0 ≤ a x := dist_nonneg
  have hle (x : X) : a x ≤ δ := by
    obtain ⟨p, hp, h⟩ := cover x
    exact (hmin x p hp).trans h.le
  have hd : δ^2 ≤ 1 := by nlinarith
  have hsx (x : X) : 1 - δ^2/2 ≤ support (a x) := by
    unfold support
    nlinarith [ha x, hle x]
  let ρ (x : X) := 1 / support (a x)
  have hp (x : X) : 0 < support (a x) := by linarith [hsx x]
  have hlo (x : X) : 1 ≤ ρ x := by
    apply (le_div_iff₀ (hp x)).mpr
    unfold support
    nlinarith [sq_nonneg (a x)]
  have hhi (x : X) : ρ x ≤ 1 + δ^2 := by
    apply (div_le_iff₀ (hp x)).mpr
    have h := mul_le_mul_of_nonneg_left (hsx x) (show 0 ≤ 1 + δ^2 by positivity)
    linarith [mul_le_mul_of_nonneg_left hd (sq_nonneg δ)]
  have ht (x : X) : ρ x * support (a x) = 1 := div_mul_cancel₀ _ (hp x).ne'
  refine ⟨S, ρ, cover, ?_, ?_⟩
  · intro x
    refine ⟨hlo x, hhi x, ?_, q x, hq x, ht x⟩
    intro p hp'
    have h : support (dist x p) ≤ support (a x) := by
      unfold support
      have hm : a x ≤ dist x p := hmin x p hp'
      nlinarith [ha x]
    exact (mul_le_mul_of_nonneg_left h (by linarith [hlo x] : 0 ≤ ρ x)).trans (ht x).le
  have h₀ (x : X) : 0 ≤ ρ x := by linarith [hlo x]
  have h₂ (x : X) : ρ x ≤ 2 := by linarith [hhi x]
  have diff (x y : X) : ρ x - ρ y ≤ 4 * δ * dist x y := by
    have h : a x ≤ dist x y + a y := (hmin x _ (hq y)).trans (dist_triangle x y (q y))
    exact radialDiff (ha x) (ha y) (hle x) (hle y) dist_nonneg h
      (h₀ x) (h₀ y) (h₂ x) (h₂ y) (ht x) (ht y)
  intro x y
  have dl := diff y x
  rw [dist_comm] at dl
  have hsq : (ρ x - ρ y)^2 ≤ (4 * δ * dist x y)^2 := by
    linarith [mul_nonneg (sub_nonneg.mpr (diff x y)) (sub_nonneg.mpr dl)]
  have hh : ρ x * ρ y ≤ 1 + 3 * δ^2 := by
    have h := mul_le_mul (hhi x) (hhi y) (h₀ y) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hd (sq_nonneg δ)]
  have hl : 1 ≤ ρ x * ρ y := by
    simpa using mul_le_mul (hlo x) (hlo y) (by norm_num) (h₀ x)
  unfold radialSq
  constructor
  · linarith [sq_nonneg (ρ x - ρ y), mul_le_mul_of_nonneg_right hl (sq_nonneg (dist x y))]
  · linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (dist x y))]
