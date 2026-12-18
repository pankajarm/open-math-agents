import OMAStatements.S_mo_270151
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_270151

namespace OMA.P_mo_270151

universe u v

/-! ### Helper lemmas on `evalMol`, `addMol`, `negMol`, `pushMol` -/

lemma evalMol_add {X : Type u} (f : X → ℝ) (μ ν : Molecule X) :
    evalMol f (addMol μ ν) = evalMol f μ + evalMol f ν := by
  induction μ with
  | nil => simp [addMol, evalMol]
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    simp only [addMol, List.cons_append, evalMol] at ih ⊢
    rw [ih]; ring

lemma evalMol_neg {X : Type u} (f : X → ℝ) (μ : Molecule X) :
    evalMol f (negMol μ) = -evalMol f μ := by
  induction μ with
  | nil => simp [negMol, evalMol]
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    simp only [negMol, List.map_cons, evalMol] at ih ⊢
    rw [ih]; ring

lemma evalMol_push {X : Type u} {Y : Type v} (f : Y → ℝ) (T : X → Y) (μ : Molecule X) :
    evalMol f (pushMol T μ) = evalMol (f ∘ T) μ := by
  induction μ with
  | nil => simp [pushMol, evalMol]
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    simp only [pushMol, List.map_cons, evalMol, Function.comp_apply] at ih ⊢
    rw [ih]

lemma evalMol_smul {X : Type u} (c : ℝ) (f : X → ℝ) (μ : Molecule X) :
    evalMol (fun x => c * f x) μ = c * evalMol f μ := by
  induction μ with
  | nil => simp [evalMol]
  | cons hd tl ih =>
    rcases hd with ⟨a, x⟩
    simp only [evalMol]
    rw [ih]; ring

lemma evalMol_add_fn {X : Type u} (f g : X → ℝ) (μ : Molecule X) :
    evalMol (fun x => f x + g x) μ = evalMol f μ + evalMol g μ := by
  induction μ with
  | nil => simp [evalMol]
  | cons hd tl ih =>
    rcases hd with ⟨a, x⟩
    simp only [evalMol]
    rw [ih]; ring

lemma evalMol_zero {X : Type u} (μ : Molecule X) :
    evalMol (fun _ => (0 : ℝ)) μ = 0 := by
  induction μ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, x⟩
    simp [evalMol, ih]

lemma pushMol_comp {X : Type u} {Y : Type v} {Z : Type*} (S : Y → Z) (T : X → Y) (μ : Molecule X) :
    pushMol S (pushMol T μ) = pushMol (S ∘ T) μ := by
  unfold pushMol
  rw [List.map_map]
  rfl

/-! ### Part 1: Exact KR isometry and pushforward contraction -/

theorem part1a (X : Type u) (M : PointedMetric X) (x y : X) :
    IsExactKRNorm M [(1, x), (-1, y)] (M.dist x y) := by
  constructor
  · intro f hf
    have hev : evalMol f [(1, x), (-1, y)] = f x - f y := by simp [evalMol]; ring
    rw [hev]
    exact hf.2 x y
  · intro K' hK'
    let f : X → ℝ := fun z => M.dist z y - M.dist M.base y
    have hf : IsLip0Unit M f := by
      refine ⟨by simp [f], fun z₁ z₂ => ?_⟩
      dsimp only [f]
      have h1 : M.dist z₁ y - M.dist z₂ y ≤ M.dist z₁ z₂ := by
        linarith [M.dist_triangle z₁ z₂ y]
      have h2 : M.dist z₂ y - M.dist z₁ y ≤ M.dist z₁ z₂ := by
        linarith [M.dist_triangle z₂ z₁ y, M.dist_symm z₂ z₁]
      rw [abs_le]
      constructor <;> linarith
    have h := hK' f hf
    have hev : evalMol f [(1, x), (-1, y)] = M.dist x y := by
      simp [evalMol, f, M.dist_self]
    rw [hev, abs_of_nonneg (M.dist_nonneg x y)] at h
    exact h

theorem part1b (X : Type u) (Y : Type v) (MX : PointedMetric X) (MY : PointedMetric Y)
    (T : X → Y) (C : ℝ) (hC : 0 ≤ C) (hbase : T MX.base = MY.base)
    (hlip : ∀ x₁ x₂ : X, MY.dist (T x₁) (T x₂) ≤ C * MX.dist x₁ x₂)
    (μ : Molecule X) (K : ℝ) (hK : KRBound MX μ K) :
    KRBound MY (pushMol T μ) (C * K) := by
  intro f hf
  rw [evalMol_push]
  by_cases hC0 : C = 0
  · subst hC0
    have hconst : ∀ x : X, f (T x) = 0 := fun x => by
      have hd : MY.dist (T x) MY.base ≤ 0 := by
        have := hlip x MX.base
        rw [hbase, zero_mul] at this
        exact this
      have hTeq : T x = MY.base :=
        MY.eq_of_dist_zero _ _ (le_antisymm hd (MY.dist_nonneg _ _))
      rw [hTeq, hf.1]
    have hzero : evalMol (f ∘ T) μ = 0 := by
      have : f ∘ T = fun _ => 0 := funext hconst
      rw [this, evalMol_zero]
    rw [hzero, abs_zero, zero_mul]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    let g : X → ℝ := fun x => C⁻¹ * f (T x)
    have hg : IsLip0Unit MX g := by
      refine ⟨by simp [g, hbase, hf.1], fun x₁ x₂ => ?_⟩
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hCpos)]
      calc C⁻¹ * |f (T x₁) - f (T x₂)|
          ≤ C⁻¹ * MY.dist (T x₁) (T x₂) := mul_le_mul_of_nonneg_left (hf.2 _ _) (inv_pos.mpr hCpos).le
        _ ≤ C⁻¹ * (C * MX.dist x₁ x₂) := mul_le_mul_of_nonneg_left (hlip x₁ x₂) (inv_pos.mpr hCpos).le
        _ = MX.dist x₁ x₂ := by rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
    have h := hK g hg
    have hev : evalMol (f ∘ T) μ = C * evalMol g μ := by
      have : f ∘ T = fun x => C * g x := funext fun x => by
        dsimp only [g, Function.comp_apply]
        rw [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
      rw [this, evalMol_smul]
    rw [hev, abs_mul, abs_of_pos hCpos]
    exact mul_le_mul_of_nonneg_left h hC

/-! ### Part 2: 1-complemented isometric embeddings -/

theorem part2 (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂) :
    let M := prodMaxMetric M₁ M₂
    (∀ (μ₁ : Molecule X₁) (K : ℝ),
      KRBound M₁ μ₁ K ↔ KRBound M (pushMol (incl₁ M₂) μ₁) K) ∧
    (∀ (μ₂ : Molecule X₂) (K : ℝ),
      KRBound M₂ μ₂ K ↔ KRBound M (pushMol (incl₂ M₁) μ₂) K) ∧
    (∀ μ : Molecule (X₁ × X₂),
      pushMol (incl₁ M₂) (pushMol Prod.fst (pushMol (incl₁ M₂) (pushMol Prod.fst μ))) =
        pushMol (incl₁ M₂) (pushMol Prod.fst μ)) ∧
    (∀ (μ : Molecule (X₁ × X₂)) (K : ℝ),
      KRBound M μ K → KRBound M (pushMol (incl₁ M₂) (pushMol Prod.fst μ)) K) ∧
    (∀ (μ : Molecule (X₁ × X₂)) (K : ℝ),
      KRBound M μ K → KRBound M (pushMol (incl₂ M₁) (pushMol Prod.snd μ)) K) := by
  let M := prodMaxMetric M₁ M₂
  have hincl₁ : ∀ (μ₁ : Molecule X₁) (K : ℝ),
      KRBound M₁ μ₁ K → KRBound M (pushMol (incl₁ M₂) μ₁) K := fun μ₁ K hK => by
    have := part1b X₁ (X₁ × X₂) M₁ M (incl₁ M₂) 1 (by norm_num) rfl
      (fun x y => by simp [M, prodMaxMetric, incl₁, M₂.dist_self, M₁.dist_nonneg]) μ₁ K hK
    simpa using this
  have hincl₂ : ∀ (μ₂ : Molecule X₂) (K : ℝ),
      KRBound M₂ μ₂ K → KRBound M (pushMol (incl₂ M₁) μ₂) K := fun μ₂ K hK => by
    have := part1b X₂ (X₁ × X₂) M₂ M (incl₂ M₁) 1 (by norm_num) rfl
      (fun x y => by simp [M, prodMaxMetric, incl₂, M₁.dist_self, M₂.dist_nonneg]) μ₂ K hK
    simpa using this
  have hfst : ∀ (μ : Molecule (X₁ × X₂)) (K : ℝ),
      KRBound M μ K → KRBound M₁ (pushMol Prod.fst μ) K := fun μ K hK => by
    have := part1b (X₁ × X₂) X₁ M M₁ Prod.fst 1 (by norm_num) rfl
      (fun p q => by simp [M, prodMaxMetric]) μ K hK
    simpa using this
  have hsnd : ∀ (μ : Molecule (X₁ × X₂)) (K : ℝ),
      KRBound M μ K → KRBound M₂ (pushMol Prod.snd μ) K := fun μ K hK => by
    have := part1b (X₁ × X₂) X₂ M M₂ Prod.snd 1 (by norm_num) rfl
      (fun p q => by simp [M, prodMaxMetric]) μ K hK
    simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ₁ K
    refine ⟨hincl₁ μ₁ K, fun hK => ?_⟩
    have h := hfst _ K hK
    have hid : pushMol Prod.fst (pushMol (incl₁ M₂) μ₁) = μ₁ := by
      rw [pushMol_comp]; simp [pushMol, incl₁]
    rwa [hid] at h
  · intro μ₂ K
    refine ⟨hincl₂ μ₂ K, fun hK => ?_⟩
    have h := hsnd _ K hK
    have hid : pushMol Prod.snd (pushMol (incl₂ M₁) μ₂) = μ₂ := by
      rw [pushMol_comp]; simp [pushMol, incl₂]
    rwa [hid] at h
  · intro μ
    rw [pushMol_comp, pushMol_comp, pushMol_comp, pushMol_comp]
    rfl
  · intro μ K hK
    exact hincl₁ _ K (hfst μ K hK)
  · intro μ K hK
    exact hincl₂ _ K (hsnd μ K hK)

/-! ### Part 3: Sharp 2-isomorphic direct-sum embedding -/

theorem part3a (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
    (μ₁ : Molecule X₁) (μ₂ : Molecule X₂) (K₁ K₂ : ℝ) :
    let M := prodMaxMetric M₁ M₂
    let J := addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)
    (KRBound M₁ μ₁ K₁ → KRBound M₂ μ₂ K₂ → KRBound M J (K₁ + K₂)) ∧
    (∀ K : ℝ, KRBound M J K →
      ∀ (f₁ : X₁ → ℝ) (f₂ : X₂ → ℝ),
        IsLip0Unit M₁ f₁ → IsLip0Unit M₂ f₂ →
        (|evalMol f₁ μ₁| + |evalMol f₂ μ₂|) / 2 ≤ K) := by
  let M := prodMaxMetric M₁ M₂
  let J := addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)
  constructor
  · intro hK₁ hK₂ f hf
    have h1 := (part2 X₁ X₂ M₁ M₂).1 μ₁ K₁ |>.mp hK₁ f hf
    have h2 := (part2 X₁ X₂ M₁ M₂).2.1 μ₂ K₂ |>.mp hK₂ f hf
    rw [evalMol_add]
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  · intro K hK f₁ f₂ hf₁ hf₂
    let s₁ : ℝ := if 0 ≤ evalMol f₁ μ₁ then 1 else -1
    let s₂ : ℝ := if 0 ≤ evalMol f₂ μ₂ then 1 else -1
    have hs₁_abs : |s₁| = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
    have hs₂_abs : |s₂| = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
    have hs₁_eq : s₁ * evalMol f₁ μ₁ = |evalMol f₁ μ₁| := by
      dsimp only [s₁]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hs₂_eq : s₂ * evalMol f₂ μ₂ = |evalMol f₂ μ₂| := by
      dsimp only [s₂]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    let F : X₁ × X₂ → ℝ := fun p => (s₁ * f₁ p.1 + s₂ * f₂ p.2) / 2
    have hF : IsLip0Unit M F := by
      refine ⟨by simp [F, M, prodMaxMetric, hf₁.1, hf₂.1], fun p q => ?_⟩
      dsimp only [F, M, prodMaxMetric]
      have hdiff : (s₁ * f₁ p.1 + s₂ * f₂ p.2) / 2 - (s₁ * f₁ q.1 + s₂ * f₂ q.2) / 2 =
          (s₁ * (f₁ p.1 - f₁ q.1) + s₂ * (f₂ p.2 - f₂ q.2)) / 2 := by ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le (s₁ * (f₁ p.1 - f₁ q.1)) (s₂ * (f₂ p.2 - f₂ q.2))
      rw [abs_mul, hs₁_abs, one_mul, abs_mul, hs₂_abs, one_mul] at htri
      have h1 := hf₁.2 p.1 q.1
      have h2 := hf₂.2 p.2 q.2
      have hm1 : M₁.dist p.1 q.1 ≤ max (M₁.dist p.1 q.1) (M₂.dist p.2 q.2) := le_max_left _ _
      have hm2 : M₂.dist p.2 q.2 ≤ max (M₁.dist p.1 q.1) (M₂.dist p.2 q.2) := le_max_right _ _
      linarith
    have h := hK F hF
    have hev : evalMol F J = (|evalMol f₁ μ₁| + |evalMol f₂ μ₂|) / 2 := by
      dsimp only [J]
      rw [evalMol_add, evalMol_push, evalMol_push]
      have hF1 : F ∘ incl₁ M₂ = fun x => (s₁ / 2) * f₁ x := funext fun x => by
        simp [F, incl₁, hf₂.1]; ring
      have hF2 : F ∘ incl₂ M₁ = fun x => (s₂ / 2) * f₂ x := funext fun x => by
        simp [F, incl₂, hf₁.1]; ring
      rw [hF1, hF2, evalMol_smul, evalMol_smul]
      linarith
    rw [hev, abs_of_nonneg (by positivity)] at h
    exact h

theorem part3b :
    let M := prodMaxMetric twoPointMetric twoPointMetric
    IsExactKRNorm M
      (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
              (pushMol (incl₂ twoPointMetric) [(-1, true)])) 1 ∧
    IsExactKRNorm M
      (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
              (pushMol (incl₂ twoPointMetric) [(1, true)])) 2 := by
  let M := prodMaxMetric twoPointMetric twoPointMetric
  constructor
  · have h := part1a (Bool × Bool) M (true, false) (false, true)
    have hdist : M.dist (true, false) (false, true) = 1 := by
      simp [M, prodMaxMetric, twoPointMetric]
    rw [hdist] at h
    exact h
  · constructor
    · intro f hf
      have hev : evalMol f (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
          (pushMol (incl₂ twoPointMetric) [(1, true)])) =
          f (true, false) + f (false, true) := by
        simp [addMol, pushMol, incl₁, incl₂, twoPointMetric, evalMol]
      rw [hev]
      have hbase : f (false, false) = 0 := hf.1
      have h1 : |f (true, false)| ≤ 1 := by
        have := hf.2 (true, false) (false, false)
        rw [hbase, sub_zero] at this
        simpa [M, prodMaxMetric, twoPointMetric] using this
      have h2 : |f (false, true)| ≤ 1 := by
        have := hf.2 (false, true) (false, false)
        rw [hbase, sub_zero] at this
        simpa [M, prodMaxMetric, twoPointMetric] using this
      exact le_trans (abs_add_le _ _) (by linarith)
    · intro K' hK'
      let f : Bool × Bool → ℝ := fun p => if p = (false, false) then 0 else 1
      have hf : IsLip0Unit M f := by
        refine ⟨by simp [f, M, prodMaxMetric, twoPointMetric], fun p q => ?_⟩
        rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp [f, M, prodMaxMetric, twoPointMetric]
      have h := hK' f hf
      have hev : evalMol f (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
          (pushMol (incl₂ twoPointMetric) [(1, true)])) = 2 := by
        simp [addMol, pushMol, incl₁, incl₂, twoPointMetric, evalMol, f]
        norm_num
      rw [hev, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      exact h

/-! ### Part 4: Quantitative off-axis separation -/

theorem part4 (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
    (x₁ : X₁) (x₂ : X₂) (μ₁ : Molecule X₁) (μ₂ : Molecule X₂) (K : ℝ) :
    let M := prodMaxMetric M₁ M₂
    let sumAxis := addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)
    KRBound M (addMol [(1, (x₁, x₂))] (negMol sumAxis)) K →
    min (M₁.dist x₁ M₁.base) (M₂.dist x₂ M₂.base) ≤ K := by
  intro M sumAxis hK
  let f : X₁ × X₂ → ℝ := fun p => min (M₁.dist p.1 M₁.base) (M₂.dist p.2 M₂.base)
  have hf : IsLip0Unit M f := by
    refine ⟨by simp [f, M, prodMaxMetric, M₁.dist_self, M₂.dist_self], fun p q => ?_⟩
    dsimp only [f, M, prodMaxMetric]
    have h1 : M₁.dist p.1 M₁.base - M₁.dist q.1 M₁.base ≤ M₁.dist p.1 q.1 := by
      linarith [M₁.dist_triangle p.1 q.1 M₁.base]
    have h2 : M₁.dist q.1 M₁.base - M₁.dist p.1 M₁.base ≤ M₁.dist p.1 q.1 := by
      linarith [M₁.dist_triangle q.1 p.1 M₁.base, M₁.dist_symm q.1 p.1]
    have h3 : M₂.dist p.2 M₂.base - M₂.dist q.2 M₂.base ≤ M₂.dist p.2 q.2 := by
      linarith [M₂.dist_triangle p.2 q.2 M₂.base]
    have h4 : M₂.dist q.2 M₂.base - M₂.dist p.2 M₂.base ≤ M₂.dist p.2 q.2 := by
      linarith [M₂.dist_triangle q.2 p.2 M₂.base, M₂.dist_symm q.2 p.2]
    set D := max (M₁.dist p.1 q.1) (M₂.dist p.2 q.2)
    have hD1 : M₁.dist p.1 q.1 ≤ D := le_max_left _ _
    have hD2 : M₂.dist p.2 q.2 ≤ D := le_max_right _ _
    rw [abs_le]
    constructor
    · have : min (M₁.dist q.1 M₁.base) (M₂.dist q.2 M₂.base) - D ≤
          min (M₁.dist p.1 M₁.base) (M₂.dist p.2 M₂.base) := by
        refine le_min ?_ ?_
        · linarith [min_le_left (M₁.dist q.1 M₁.base) (M₂.dist q.2 M₂.base)]
        · linarith [min_le_right (M₁.dist q.1 M₁.base) (M₂.dist q.2 M₂.base)]
      linarith
    · have : min (M₁.dist p.1 M₁.base) (M₂.dist p.2 M₂.base) - D ≤
          min (M₁.dist q.1 M₁.base) (M₂.dist q.2 M₂.base) := by
        refine le_min ?_ ?_
        · linarith [min_le_left (M₁.dist p.1 M₁.base) (M₂.dist p.2 M₂.base)]
        · linarith [min_le_right (M₁.dist p.1 M₁.base) (M₂.dist p.2 M₂.base)]
      linarith
  have h := hK f hf
  have haxis1 : f ∘ incl₁ M₂ = fun _ => 0 := funext fun a => by
    simp [f, incl₁, M₂.dist_self, M₁.dist_nonneg]
  have haxis2 : f ∘ incl₂ M₁ = fun _ => 0 := funext fun b => by
    simp [f, incl₂, M₁.dist_self, M₂.dist_nonneg]
  have hev : evalMol f (addMol [(1, (x₁, x₂))]
      (negMol (addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)))) =
      min (M₁.dist x₁ M₁.base) (M₂.dist x₂ M₂.base) := by
    rw [evalMol_add, evalMol_neg, evalMol_add, evalMol_push, evalMol_push,
        haxis1, haxis2, evalMol_zero, evalMol_zero]
    simp [evalMol, f]
  rw [hev, abs_of_nonneg (le_min (M₁.dist_nonneg x₁ M₁.base) (M₂.dist_nonneg x₂ M₂.base))] at h
  exact h

end OMA.P_mo_270151

theorem OMA.solution : type_of% @OMA.S_mo_270151.main :=
  ⟨OMA.P_mo_270151.part1a,
   OMA.P_mo_270151.part1b,
   OMA.P_mo_270151.part2,
   OMA.P_mo_270151.part3a,
   OMA.P_mo_270151.part3b,
   OMA.P_mo_270151.part4⟩
